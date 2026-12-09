# The asymptotic acyclic edge coloring conjecture

Qian Peng and Peiwei Wu · December 9, 2026 · Version 2.0.0

For every $E>0$, every finite simple graph of maximum degree at most $D$ admits an acyclic edge coloring with at most $(1+E)D$ colors once $D$ is sufficiently large in terms of $E$. In particular, the acyclic chromatic index has leading term equal to the maximum degree. The conjectured additive bound of two extra colors remains open.

[Read the preprint (PDF)](asymptotic_acyclic_edge_coloring.pdf) · [LaTeX source](asymptotic_acyclic_edge_coloring.tex) · [Citation metadata](CITATION.cff)

## Proof

An assignment specifies a color for one edge. The proof samples assignments independently and prunes their incidence graph. On each fixed pruned host the synchronous selection rule accepts every remaining assignment with probability $\tau/d$. Each prescribed assignment must also have been sampled, with probability $d/Q$. Together these give a cost of order $1/Q$ per prescribed color assignment.

The main estimate bounds the probability of prescribing both colors and blank edges in the same partial coloring. Each specified edge pays its own probability factor, even when one color occurs repeatedly. This makes it possible to count intermediate bichromatic cycles through a vertex and squares that could be closed when blank edges receive fresh colors. The last recoloring eliminates long cycles by an explicit application of Bernshteyn’s Local Cut Lemma.

Correspondence goes to Qian Peng at qianpeng@student.unimelb.edu.au. The 2020 Mathematics Subject Classification is 05C15 (primary) and 05D40 (secondary). [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

## Finite verification

The standalone Python program requires Python 3.8 or later and uses only the standard library and one thread. The recorded `verification_summary.json` was verified on CPython 3.13. The manuscript proves the theorem and the uniform probability estimates analytically. [Verifier](verify_asymptotic_acyclic_edge.py) · [Recorded results](verification_summary.json)

| Check | Scope |
| --- | --- |
| Exact tree law | All 78,125 outcomes on a seven-assignment, two-round incidence tree. Integer weights check 14 selection marginals and 20 directed willingness probabilities. For the three-center and four-center vectors of relaxed upper events, all $2^3$ and $2^4$ indicator-pattern probabilities, respectively, equal the products of their marginals. This checks full mutual independence within each vector. |
| Branch supports | On 300 seeded abstract incidence trees, the constructed tape-support sets are checked for pairwise disjointness over 27,300 center pairs. These include the shortest admissible distances and the raw time retained by a blank center. |
| Overlapping cycles | For each even length from 4 through 12, the program counts unfixed vertices directly from pinned endpoints. It checks $j-2b$ for all 238 nonempty matching-pin patterns on either parity and $j-b-n-2$ for all 677 nonempty shared-edge patterns avoiding the root edge and its neighbors. Here $b$ counts shared edges and $n$ counts their runs. |
| Other finite checks | Fresh attachments, correlations on paths, overlapping marked witnesses, shared-edge cancellation, palette budgets, and thresholds for recoloring long cycles. |
| Complete bipartite samples | Five seeded samples on $K_{80,80}$ use illustrative parameters. The degree is 80, the palette has 120 colors, and the Bernoulli rate is 0.01 (mean sampled job degree 1.2). Three rounds use $\mu=0.12$, target selection mass 0.042 per round and floating-point forward probabilities. The resource cap is 5 and the square-factor cap per assignment is 6. Incidence cutoff 6 need not give tree neighborhoods for three rounds and leaves 759 to 890 square factors per sample. Cutoff 110 eliminates all square factors in all five samples. At both cutoffs the program checks properness and absence of bichromatic squares directly on the selected edge sets. |

To regenerate the summary, run the command below in this directory.

```sh
OMP_NUM_THREADS=1 python3 -B verify_asymptotic_acyclic_edge.py
```

To compare a new run byte for byte with the recorded JSON without creating a second file, use standard output.

```sh
OMP_NUM_THREADS=1 python3 -B verify_asymptotic_acyclic_edge.py --output - | cmp verification_summary.json -
```

## Lean 4 formalization

The Lean proof of Theorem 1 assigns colors to the edges of a Mathlib `SimpleGraph` and rules out two-color cycles. The theorem `AECC.asymptotic_acyclic_edge_coloring` transports the result from `Fin n` to any finite vertex type. The 31 source files use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Theorem statement](lean/AECC/SpecGate.lean) · [Main theorem](lean/AECC/MainTheorem.lean)

To build the proof and check its export, run these commands from the repository root with `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` available in the Lake environment.

```sh
cd lean
lake build AECC AECC.MainTheorem
python3 -B check_lean.py
```

The verifier checks the source and axiom dependencies, then exports the main theorem and its definitional equality check. Both Lean kernels accepted the 32,560-declaration export. The independent Rust typechecker `nanoda_bin` reported 34,131 declarations checked without errors. To repeat the fresh check of the module and its imports as well, run `python3 -B check_lean.py --fresh` from `lean/`. [Verification script](lean/check_lean.py)

## Building the paper

The LaTeX source contains both TikZ figures and the bibliography. Build it with Tectonic.

```sh
tectonic asymptotic_acyclic_edge_coloring.tex
```

## License

The manuscript, figures, documentation and verification summary use Creative Commons Attribution 4.0 International. The MIT License covers `verify_asymptotic_acyclic_edge.py` and the Lean 4 formalization under `lean/`. [License terms](LICENSE)
