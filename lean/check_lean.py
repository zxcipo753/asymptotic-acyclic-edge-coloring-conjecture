#!/usr/bin/env python3
"""Standalone audit and double-kernel replay verifier for the AECC Lean 4 formalization.

Checks source hygiene (zero `sorry`, `admit`, `axiom`, `native_decide`, or unsafe overrides),
builds `AECC` and `AECC.MainTheorem`, inspects `#print axioms`, exports the closed proof term
for `AECC.asymptotic_acyclic_edge_coloring` and `AECC.spec_gate_rfl` via `leanexport`, and
replays the export independently through Lean's kernel (`leanchecker` and
`leanchecker-paranoid`) as well as the Rust typechecker `nanoda_bin`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "AECC.MainTheorem"
EXPORT_TARGETS = (
    "AECC.asymptotic_acyclic_edge_coloring",
    "AECC.spec_gate_rfl",
)
AXIOM_CHECK_TARGETS = (
    "AECC.asymptotic_acyclic_edge_coloring",
    "AECC.spec_gate_rfl",
    "AECC.TrajMoments.fin_asymptotic_acyclic_edge_coloring",
    "AECC.TrajMoments.exists_hostData",
)
FORBIDDEN_PATTERN = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\s|@\[(?:implemented_by|extern)\b"
)
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def build_base_env() -> dict[str, str]:
    """Return process environment with Elan's `bin` directory prepended if present."""
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    """Locate Lean 4 and kernel binaries via `lake env` without hardcoded user paths."""
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f'command -v {name} || true' for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def scan_sources(root: Path) -> tuple[int, int]:
    """Verify all `.lean` files contain zero `sorry`, `admit`, custom axioms, or unsafe escape hatches."""
    files = [root / "AECC.lean", *sorted((root / "AECC").rglob("*.lean"))]
    total_lines = 0
    hits: list[str] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        total_lines += len(lines)
        for lineno, line in enumerate(lines, start=1):
            if FORBIDDEN_PATTERN.search(line):
                hits.append(f"{path.relative_to(root)}:{lineno}: {line.strip()}")
    if hits:
        preview = "\n".join(hits[:20])
        raise RuntimeError(f"Forbidden Lean constructs found ({len(hits)} hits):\n{preview}")
    return len(files), total_lines


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    """Run a verification subprocess and fail loudly if it returns nonzero."""
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> dict[str, list[str]]:
    """Verify `#print axioms` in Lean 4 for the public theorem and bridge exports."""
    snippet_lines = ["import AECC"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for line in proc.stdout.splitlines():
        m = AXIOM_LINE_RE.match(line.strip())
        if m:
            name, raw_ax = m.group(1), m.group(2).strip()
            reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
            continue
        m0 = NO_AXIOM_LINE_RE.match(line.strip())
        if m0:
            reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    """Stream-audit the `leanexport` NDJSON proof closure for axioms and target theorems."""
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    """Compress the verified NDJSON export deterministically and return archive SHA-256."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true", help="Skip `lake build AECC AECC.MainTheorem`.")
    parser.add_argument(
        "--fresh",
        action="store_true",
        help="Also run `lake env leanchecker --fresh AECC.MainTheorem` (re-checks full Mathlib imports).",
    )
    parser.add_argument(
        "--allow-missing-nanoda",
        action="store_true",
        help="Skip `nanoda_bin` replay only if the binary is unavailable on this host.",
    )
    parser.add_argument("--threads", type=int, default=4, help="Thread count passed to `nanoda_bin`.")
    parser.add_argument("--archive", type=Path, help="Optional `.ndjson.gz` destination for the proof export.")
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()

    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    file_count, total_lines = scan_sources(root)
    print(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs")

    if args.skip_build:
        print("[2/6] Build skipped (--skip-build)")
    else:
        run_checked([str(bins["lake"]), "build", "AECC", MAIN_MODULE], root, env, "lake build")
        print("[2/6] `lake build AECC AECC.MainTheorem` exited 0")

    axioms_map = check_print_axioms(root, env, bins["lake"])
    print("[3/6] `#print axioms` OK:")
    for name in AXIOM_CHECK_TARGETS:
        print(f"      - {name}: {axioms_map[name]}")

    with tempfile.TemporaryDirectory(prefix="aecc-lean-verify-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "aecc_main.ndjson"
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        print(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['total_exported_decls']} declarations, "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}"
        )

        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        print(f"[5/6] `leanchecker --from-export`: {lc_out.strip().splitlines()[-1]}")

        if "leanchecker-paranoid" in bins:
            lcp_out = run_checked(
                [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
                root,
                env,
                "leanchecker-paranoid --from-export",
            )
            print(f"      `leanchecker-paranoid --from-export`: {lcp_out.strip().splitlines()[-1]}")

        if args.fresh:
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            print("      `lake env leanchecker --fresh AECC.MainTheorem`: exit 0")

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            last_line = nanoda_out.strip().splitlines()[-1]
            print(f"[6/6] `nanoda_bin`: {last_line}")
        elif args.allow_missing_nanoda:
            print("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda and binary not found)")
        else:
            raise FileNotFoundError(
                "`nanoda_bin` not found in `lake env`; install `nanoda_bin` or pass --allow-missing-nanoda"
            )

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            print(f"      Wrote archive {args.archive} (sha256={gz_sha})")

    elapsed = time.monotonic() - t0
    print(f"ALL CHECKS PASSED in {elapsed:.1f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
