#!/usr/bin/env python3
"""Finite checks for The asymptotic acyclic edge coloring conjecture.

Python 3.8+, standard library, one thread. Use --output - to write JSON to stdout.
"""

import argparse
import json
import math
import random
import sys
from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def cutoff_for(alpha, delta):
    rho = (1 + 1 / alpha) / 2
    assert 1 / alpha < rho < 1
    z0, w = delta / 8, delta / 4

    def small_enough(half_length):
        tail = rho ** (2 * half_length) / (1 - rho ** 2)
        return 9 * tail < z0 / 4 and 27 * tail < w / 8

    low, high = 2, 3
    while not small_enough(high):
        low, high = high, 2 * high
    while high - low > 1:
        middle = (low + high) // 2
        if small_enough(middle):
            high = middle
        else:
            low = middle
    assert high == 3 or not small_enough(high - 1)
    return 2 * high


def recoloring_threshold(degree, density):
    """Bracket the ceiling with directed neighbors of correctly rounded logs."""
    c = Fraction(math.ceil(density * degree), degree)
    assert 0 < c <= Fraction(1, 32)
    argument = 4 * degree / c ** 2
    with localcontext() as ctx:
        ctx.prec = 70
        ratio = Decimal(argument.numerator) / Decimal(argument.denominator)
        lower_log = Fraction(ratio.next_minus().ln().next_minus())
        upper_log = Fraction(ratio.next_plus().ln().next_plus())
        length = math.ceil(2 * upper_log / c ** 2)
        assert length == math.ceil(2 * lower_log / c ** 2)
        # log(1-c^2/2) <= -c^2/2 proves the old-cycle charge at this L.
        assert length * c ** 2 / 2 >= upper_log
    return length


def parameter_checks():
    samples = {}
    for alpha in (Fraction(101, 100), Fraction(8, 5), Fraction(9, 5)):
        delta = Fraction(1, 512 ** 2)
        samples[str(alpha)] = cutoff_for(alpha, delta)
        assert 3 * (delta / 96) <= (delta / 4) / 4

    xi = Fraction(1, 128)
    zeta = xi / 8
    for cutoff in (6, 8):
        rank_sum = sum(2 ** (j - 1) for j in range(4, cutoff, 2))
        # exp(8s) < 2^(16s) gives an integer upper bound for the horizon.
        horizon = math.ceil((2 / xi) ** 3) * 2 ** (16 * rank_sum)
        ties = (1 + zeta) ** 2 * horizon ** 2 / 2
        current = (1 + zeta) * horizon
        rounds = math.ceil(4 * (ties + current) / xi) + 4 * horizon
        assert Fraction(horizon, rounds) <= Fraction(1, 4)
        assert (ties + current) / rounds <= xi / 4
        assert (1 + zeta) * (1 - xi) + xi / 4 <= 1 - xi / 2
        radius = 2 * rounds + 4
        length = 10 * radius + 10
        size = 1 + cutoff * length
        power = 10 * (cutoff + 2) * (length + 2)
        nu = Fraction(1, 8 * (size + 1))
        theta = min(nu / 4, Fraction(1, 8 * (power + 1)))
        assert 2 * (3 * radius + 1) + 1 < length
        assert size * nu + power * theta < Fraction(1, 4)

    x = Fraction(1, 32)
    completion = 8 * x + 4 * (2 * x) ** 2 / (1 - (2 * x) ** 2)
    completion += 4 * x + 8 * x ** 2 / (1 - 2 * x)
    local_cut = 2 * x + x ** 4 / (1 - x ** 2) + 2 * x / (1 - x)
    assert completion < 1 and local_cut <= Fraction(1, 4)
    budgets = {}
    for surplus in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)):
        alpha = 1 + surplus / 4
        delta = (surplus / 512) ** 2
        z0, w = delta / 8, delta / 4
        eta = w / 24
        density = min(surplus / 16, Fraction(1, 64))
        cutoff = cutoff_for(alpha, delta)
        rho = (1 + 1 / alpha) / 2
        tail = rho ** cutoff / (1 - rho ** 2)
        ratio = Fraction(6, 5)
        assert ratio ** 2 * tail < z0 / 10
        assert 2 * ratio * rho ** 2 * eta <= w / 10
        assert 2 * ratio ** 3 * tail < w / 10
        assert 2 * w + 2 * z0 == 3 * delta / 4
        margin = surplus - surplus / 4 - density
        assert margin > 0 and margin ** 2 > 32 ** 2 * (2 * delta)
        slack = min(Fraction(1, 16), delta / 32, eta / 32)
        assert (1 - slack) / alpha < rho
        assert 1 - (1 - slack / 8) * (1 - slack) < 2 * slack < min(delta / 8, eta)
        thresholds = {str(d): recoloring_threshold(d, density)
                      for d in (10 ** 4, 10 ** 6, 10 ** 9)}
        # At D = denominator(c0) * 2^n, c_D=c0. Using 1/2 < log 2 < 1
        # and log v <= v, this checks a square-log cutoff without forming D.
        n = math.ceil(32 / density ** 2)
        log_offset = math.ceil(4 * density.denominator / density ** 2)
        # Bound log(v) by its binary length (v is a positive integer bound).
        offset_bound = log_offset.bit_length()
        assert Fraction(n ** 2, 4) > 2 * (n + offset_bound) / density ** 2
        budgets[str(surplus)] = {"cycle_cutoff": cutoff, "recoloring_thresholds": thresholds}
    return {"fixed_palette_cutoffs": samples, "surplus_examples": budgets,
            "completion_charge_bound": str(completion), "local_cut_charge_ratio": str(local_cut)}


def path_proposal_checks():
    colors, bite = 3, Fraction(1, 3)
    z = bite / colors
    weights = [1 - bite] + [z] * colors

    def distribution(length):
        law = defaultdict(Fraction)
        for raw in product(range(colors + 1), repeat=length):
            result = []
            for i, color in enumerate(raw):
                conflict = ((i > 0 and raw[i - 1] == color)
                            or (i + 1 < length and raw[i + 1] == color))
                result.append(0 if conflict else color)
            law[tuple(result)] += math.prod(weights[c] for c in raw)
        assert sum(law.values()) == 1
        return law

    path = distribution(3)
    first = sum(p for x, p in path.items() if x[0] == 1)
    both = sum(p for x, p in path.items() if x[0] == x[2] == 1)
    assert first == z * (1 - z) and both == z ** 2 * (1 - z)
    assert both > first ** 2
    pair = distribution(2)
    blank = sum(p for x, p in pair.items() if x[1] == 0)
    pinned = sum(p for x, p in pair.items() if x[0] == 1)
    assert pair[1, 1] == 0 and blank == 1 - bite + bite * z
    assert pair[1, 0] / pinned == (1 - bite) / (1 - z) > blank
    return {"three_edge_outcomes": (colors + 1) ** 3, "two_edge_outcomes": (colors + 1) ** 2,
            "two_end_probability": str(both), "conditional_vacancy": str(pair[1, 0] / pinned)}


def incidence_rank(assignments):
    """Cycle rank of the induced resource and alternating-cycle incidence graph."""
    graph = defaultdict(set)
    at_vertex = defaultdict(list)

    def link(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for u, v, color in sorted(assignments):
        node = ("assignment", u, v, color)
        link(node, ("job", u, v))
        for end in (u, v):
            link(node, ("resource", end, color))
        at_vertex[u].append((v, color, node))
        at_vertex[v].append((u, color, node))

    def walk(start, vertex, visited, colors, edges):
        for neighbor, color, node in at_vertex[vertex]:
            if len(colors) == 1 and color == colors[0]:
                continue
            if len(colors) >= 2 and color != colors[len(colors) % 2]:
                continue
            if neighbor == start and len(edges) + 1 in (4, 6):
                cycle = frozenset(edges + [node])
                for member in cycle:
                    link(member, ("cycle", cycle))
            elif neighbor not in visited and len(edges) < 5:
                walk(start, neighbor, visited | {neighbor}, colors + [color], edges + [node])

    for start in at_vertex:
        walk(start, start, {start}, [], [])
    components = 0
    seen = set()
    for node in graph:
        if node in seen:
            continue
        components += 1
        stack = [node]
        seen.add(node)
        while stack:
            new = graph[stack.pop()] - seen
            seen.update(new)
            stack.extend(new)
    return sum(map(len, graph.values())) // 2 - len(graph) + components


def fresh_extension_checks():
    edges = {(0, 1), (1, 2), (2, 3), (0, 3)}
    grown = {(u, v, color) for u, v in edges for color in (0, 1)}
    base = incidence_rank(grown)
    assert base > 0
    ranks = []
    for extension in (
        {(0, 1, 2)}, {(0, 4, 0)},
        {(0, 5, 3), (5, 6, 0), (1, 6, 3)},
        {(0, 7, 4), (7, 8, 0), (8, 9, 4), (9, 10, 0), (1, 10, 4)},
    ):
        grown.update(extension)
        ranks.append(incidence_rank(grown))
        assert ranks[-1] == base
    reused = {(0, 11, 3), (11, 12, 0), (1, 12, 3)}
    reused_rank = incidence_rank(grown | reused)
    assert reused_rank > base
    return {"initial_rank": base, "fresh_extension_ranks": ranks, "reused_color_rank": reused_rank}


def marked_path_checks():
    # Two length-five paths need bit pairs (0, 1) and (0, 2) in the test color.
    q = Fraction(2, 7)
    safe = Fraction(0)
    for bits in product((0, 1), repeat=3):
        if not (bits[0] and (bits[1] or bits[2])):
            safe += q ** sum(bits) * (1 - q) ** (3 - sum(bits))
    assert safe == 1 - q + q * (1 - q) ** 2
    lower_bound = (1 - q ** 2) ** 2
    assert safe > lower_bound
    return {"bit_outcomes": 8, "no_witness": str(safe), "product_bound": str(lower_bound)}


def incidences(count, members):
    incident = [[] for _ in range(count)]
    for factor, group in enumerate(members):
        for x in group:
            incident[x].append(factor)
    return incident


def forward_probabilities(members, cycles, incident, rounds, mu, target):
    """Tree recursions, with exact or floating arithmetic according to inputs."""
    willing, keep = {}, {}
    for time in range(1, rounds + 1):
        passed = {}
        for factor, group in enumerate(members):
            signals = {x: mu + sum(willing[x, factor, t] for t in range(1, time))
                       for x in group}
            for x in group:
                others = [signals[y] for y in group if y != x]
                if factor in cycles:
                    passed[x, factor] = 1 - math.prod(others)
                else:
                    passed[x, factor] = math.prod(1 - z for z in others)
        for x, factors in enumerate(incident):
            mass = mu * math.prod(passed[x, h] for h in factors)
            keep[x, time] = min(1, target / mass) if mass else 1
            for factor in factors:
                other_pass = math.prod(passed[x, h] for h in factors if h != factor)
                willing[x, factor, time] = mu * keep[x, time] * other_pass
    return keep, willing


def play_rounds(members, cycles, incident, raw, kept, rounds):
    """Run the tape-driven rule itself. Zero represents an infinite raw time."""
    selected, messages, failed_tests = {}, {}, {}
    for time in range(1, rounds + 1):
        signals = [sum((y, h) in messages or raw[y] == time for y in group)
                   for h, group in enumerate(members)]
        for x, factors in enumerate(incident):
            if raw[x] != time or not kept[x]:
                continue
            failed = {h for h in factors if signals[h] >= (len(members[h]) if h in cycles else 2)}
            failed_tests[x] = failed
            if not failed:
                selected[x] = time
            for h in factors:
                if not (failed - {h}):
                    messages[x, h] = time
    return selected, messages, failed_tests


def exact_tree_checks():
    # 0--4 and 5--6 share their respective jobs. 1--5 share an endpoint color.
    members = ((0, 4), (1, 5), (0, 1, 2, 3), (5, 6))
    cycles = {2}
    incident = incidences(7, members)
    mu, target = Fraction(1, 4), Fraction(3, 32)
    keep, expected = forward_probabilities(members, cycles, incident, 2, mu, target)
    choices = []
    denominator = 1
    for x in range(7):
        options = [(0, False, 1 - 2 * mu)]
        for time in (1, 2):
            coin = keep[x, time]
            assert 0 < coin <= 1
            options.extend(((time, True, mu * coin), (time, False, mu * (1 - coin))))
        scale = math.prod(weight.denominator for _, _, weight in options)
        choices.append([(t, b, int(weight * scale)) for t, b, weight in options])
        denominator *= scale

    selection, willingness = Counter(), Counter()
    actual_joint = Counter()
    pattern_weights = {3: Counter(), 4: Counter()}
    total = outcomes = 0
    for states in product(*choices):
        raw, kept, weights = zip(*states)
        weight = math.prod(weights)
        total += weight
        outcomes += 1
        selected, messages, failed = play_rounds(members, cycles, incident, raw, kept, 2)
        for x, time in selected.items():
            selection[x, time] += weight
        for (x, h), time in messages.items():
            willingness[x, h, time] += weight
        for h, group in enumerate(members):
            count = sum(x in selected for x in group)
            assert count <= (len(group) - 1 if h in cycles else 1)
        blank_left = all(x not in selected for x in members[0])
        blank_right = all(x not in selected for x in members[3])
        triple = 1 in selected and 3 in selected and blank_left
        # Removing the square leaves the endpoint-color factor at assignment 1.
        upper_left = raw[0] != 0 or blank_left
        three = (kept[1] and 1 not in failed[1], kept[3], upper_left)
        # In the four-center event assignment 1 also ignores child 5.
        four = (kept[1], kept[3], upper_left, raw[5] != 0 or blank_right)
        for upper, actual in ((three, triple), (four, triple and blank_right)):
            size = len(upper)
            assert not actual or all(upper)
            actual_joint[size] += weight * actual
            pattern_weights[size][upper] += weight

    assert outcomes == 5 ** 7 and total == denominator
    assert all(Fraction(selection[x, t], total) == target for x in range(7) for t in (1, 2))
    assert all(Fraction(willingness[key], total) == val for key, val in expected.items())
    probabilities = {}
    for size, law in pattern_weights.items():
        assert sum(law.values()) == total
        marginals = [sum(weight for pattern, weight in law.items() if pattern[i])
                     for i in range(size)]
        assert all(0 < mass < total for mass in marginals)
        # Multiply the product-law identity by total ** size to use integers.
        scale = total ** (size - 1)
        for pattern in product((False, True), repeat=size):
            product_mass = math.prod(mass if present else total - mass
                                     for present, mass in zip(pattern, marginals))
            assert law[pattern] * scale == product_mass

        all_success = law[(True,) * size]
        assert 0 < actual_joint[size] <= all_success
        probabilities[str(size)] = {"actual": str(Fraction(actual_joint[size], total)),
                                    "relaxed": str(Fraction(all_success, total))}
    return {"outcomes": outcomes, "selection_marginals": 14, "directed_message_probabilities": len(expected),
            "selection_mass_per_round": str(target), "joint_probabilities": probabilities}


def sample_incidence_tree(rng):
    """Generate a finite tree with one job and two endpoint resources per assignment."""
    kinds = ["assignment"]
    adjacency = [[]]

    def attach(parent, kind):
        node = len(kinds)
        kinds.append(kind)
        adjacency.append([parent])
        adjacency[parent].append(node)
        return node

    active = deque([0])
    while active and len(kinds) < 245:
        x = active.popleft()
        for _ in range(rng.randint(2, 4)):
            neighbors = [kinds[h] for h in adjacency[x]]
            value = rng.random()
            if value < 0.35 and "job" not in neighbors:
                kind = "job"
            elif value < 0.70 and neighbors.count("endpoint") < 2:
                kind = "endpoint"
            else:
                kind = "cycle"
            h = attach(x, kind)
            children = rng.choice((3, 5)) if kind == "cycle" else rng.randint(1, 3)
            for _ in range(children):
                active.append(attach(h, "assignment"))
    for x in range(len(kinds)):
        if kinds[x] == "assignment":
            neighbors = [kinds[h] for h in adjacency[x]]
            if "job" not in neighbors:
                attach(x, "job")
            for _ in range(2 - neighbors.count("endpoint")):
                attach(x, "endpoint")
    return kinds, adjacency


def center_support(root, centers, kinds, adjacency, radius):
    parent = {root: None}
    distance = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        if distance[u] < 2 * radius:
            for v in adjacency[u]:
                if v not in parent:
                    parent[v] = u
                    distance[v] = distance[u] + 1
                    queue.append(v)

    cuts, raw_only = set(), set()
    for target in centers:
        if target == root or target not in parent:
            continue
        first, second = target, None
        while parent[first] != root:
            first, second = parent[first], first
        if kinds[root] == "job":
            assert kinds[first] == "assignment"
            cuts.add((root, first))
            raw_only.add(first)
        elif kinds[first] == "cycle":
            cuts.add((root, first))
        else:
            assert second is not None and kinds[second] == "assignment"
            cuts.add((first, second))

    # Count an assignment even if its raw time is the only tape entry read.
    tapes = set(raw_only)
    queue.append(root)
    while queue:
        u = queue.popleft()
        if kinds[u] == "assignment":
            tapes.add(u)
        if distance[u] < radius:
            for v in adjacency[u]:
                if parent.get(v) == u and (u, v) not in cuts:
                    queue.append(v)
    return tapes, distance


def tree_support_checks():
    rng = random.Random(12345)
    radius = 4
    cases = Counter()
    for _ in range(300):
        kinds, adj = sample_incidence_tree(rng)
        assignments = [x for x, kind in enumerate(kinds) if kind == "assignment"]
        jobs = [x for x, kind in enumerate(kinds) if kind == "job"]
        rng.shuffle(assignments)
        rng.shuffle(jobs)
        centers, resources = [], set()
        for x in assignments:
            incident_resources = {h for h in adj[x] if kinds[h] != "cycle"}
            if incident_resources.isdisjoint(resources) and rng.random() < 0.30:
                centers.append(x)
                resources.update(incident_resources)
                if len(centers) == 8:
                    break
        blanks = [e for e in jobs if e not in resources and rng.random() < 0.35][:6]
        centers.extend(blanks)
        assert len(centers) >= 2
        supports = {c: center_support(c, centers, kinds, adj, radius) for c in centers}
        for x, y in combinations(centers, 2):
            tapes, distances = supports[x]
            assert tapes.isdisjoint(supports[y][0])
            name = "-".join(sorted((kinds[x], kinds[y])))
            distance = distances.get(y)
            group = "far" if distance is None else str(distance)
            cases[name + "/" + group] += 1
    for name, closest in (("assignment-assignment", 2), ("assignment-job", 3), ("job-job", 4)):
        assert cases[name + "/" + str(closest)] > 0
        assert cases[name + "/" + str(closest + 2)] > 0 and cases[name + "/far"] > 0
    return {"seed": 12345, "trees": 300, "radius": radius, "center_pairs": sum(cases.values()),
            "pairs_by_type_and_distance": dict(cases)}


def bipartite_factors(assignments):
    """All resources and distinct alternating squares, using opposite equal arms."""
    resources, by_color, by_edge = defaultdict(list), defaultdict(list), defaultdict(dict)
    for index, (u, v, color) in enumerate(assignments):
        resources[("job", u, v)].append(index)
        resources[("endpoint", u, color)].append(index)
        resources[("endpoint", v, color)].append(index)
        by_color[color].append((u, v, index))
        by_edge[u, v][color] = index
    members = [tuple(group) for group in resources.values()]
    first_cycle = len(members)
    for color, edges in sorted(by_color.items()):
        for (u, v, a), (x, y, b) in combinations(edges, 2):
            if u == x or v == y:
                continue
            first = by_edge.get((u, y))
            second = by_edge.get((x, v))
            if first and second:
                for other in sorted(first.keys() & second.keys()):
                    if other > color:
                        members.append((a, b, first[other], second[other]))
    return members, set(range(first_cycle, len(members)))


def assignments_on_short_cycles(count, members, cutoff):
    """Find cycles through the root by meeting two distinct first branches."""
    adjacency = [[] for _ in range(count + len(members))]
    for h, group in enumerate(members, count):
        adjacency[h] = group
        for x in group:
            adjacency[x].append(h)
    degrees = list(map(len, adjacency))
    queue = deque(u for u, degree in enumerate(degrees) if degree < 2)
    while queue:
        u = queue.popleft()
        for v in adjacency[u]:
            if degrees[v] >= 2:
                degrees[v] -= 1
                if degrees[v] == 1:
                    queue.append(v)
    core = {u: [v for v in adjacency[u] if degrees[v] >= 2]
            for u, degree in enumerate(degrees) if degree >= 2}

    def on_cycle(root):
        # In the graph minus root, find a short path between two of its neighbors.
        origins = {v: v for v in core[root]}
        distance = dict.fromkeys(origins, 1)
        queue = deque(origins)
        while queue:
            u = queue.popleft()
            depth = distance[u]
            for v in core[u]:
                if v == root:
                    continue
                if v in origins:
                    if origins[v] != origins[u] and depth + distance[v] + 1 <= cutoff:
                        return True
                elif depth < cutoff // 2:
                    origins[v] = origins[u]
                    distance[v] = depth + 1
                    queue.append(v)
        return False

    return {x for x in range(count) if x in core and on_cycle(x)}


def prune_bipartite_sample(sample, cutoff):
    members, _ = bipartite_factors(sample)
    removed = assignments_on_short_cycles(len(sample), members, cutoff)
    first = [assignment for i, assignment in enumerate(sample) if i not in removed]
    members, cycles = bipartite_factors(first)
    incident = incidences(len(first), members)
    cycle_cap = math.floor(4 * Fraction(6, 5) ** 3)
    marked = {x for x, factors in enumerate(incident)
              if sum(h in cycles for h in factors) > cycle_cap}
    for h, group in enumerate(members):
        if h not in cycles and len(group) > 5:
            marked.update(group)
    remaining = [assignment for i, assignment in enumerate(first) if i not in marked]
    members, cycles = bipartite_factors(remaining)
    incident = incidences(len(remaining), members)
    assert not assignments_on_short_cycles(len(remaining), members, cutoff)
    assert all(len(group) <= 5 for h, group in enumerate(members) if h not in cycles)
    assert all(sum(h in cycles for h in factors) <= cycle_cap for factors in incident)
    return remaining, members, cycles, incident


def audit_bipartite_output(chosen):
    """Check the colored graph independently of its assignment factors."""
    jobs, resources = set(), set()
    rows = defaultdict(dict)
    for u, v, color in chosen:
        assert (u, v) not in jobs
        assert (u, color) not in resources and (v, color) not in resources
        jobs.add((u, v))
        resources.update(((u, color), (v, color)))
        rows[u][v] = color
    for u, x in combinations(rows, 2):
        pairs = set()
        for v in rows[u].keys() & rows[x].keys():
            pair = (rows[u][v], rows[x][v])
            assert pair[::-1] not in pairs
            pairs.add(pair)


def graph_trials():
    side, palette, rounds = 80, 120, 3
    mu, target = 0.12, 0.12 * 0.7 / 2
    rng = random.Random(99)
    full_cutoff = 10 * (2 * rounds + 4) + 10
    results = []
    for _ in range(5):
        sample = [(u, v, c) for u in range(side) for v in range(side, 2 * side)
                  for c in range(palette) if rng.random() < 0.01]
        # The same assignment tapes are used for both pruning radii.
        raw, marks = {}, {}
        for assignment in sample:
            draw = rng.random()
            raw[assignment] = int(draw / mu) + 1 if draw < rounds * mu else 0
            marks[assignment] = rng.random()
        row = {"sampled_assignments": len(sample)}
        for cutoff in (6, full_cutoff):
            remaining, members, cycles, incident = prune_bipartite_sample(sample, cutoff)
            assert len(remaining) > 0
            keep, _ = forward_probabilities(members, cycles, incident, rounds, mu, target)
            times = [raw[a] for a in remaining]
            kept = [bool(t) and marks[a] < keep[x, t]
                    for x, (a, t) in enumerate(zip(remaining, times))]
            selected, _, _ = play_rounds(members, cycles, incident, times, kept, rounds)
            chosen = [remaining[x] for x in selected]
            audit_bipartite_output(chosen)
            assert chosen
            row[str(cutoff)] = {"retained_assignments": len(remaining), "square_factors": len(cycles),
                                "selected_jobs": len(chosen)}
        results.append(row)
    return {"graph": "K_80,80", "seed": 99, "palette": palette, "rounds": rounds,
            "incidence_cutoffs": [6, full_cutoff], "samples": results}


def overlap_checks():
    # Edge i joins vertices i and i+1 modulo j. Count free vertices directly
    # from the endpoints fixed by the pins, independently of the gap formulas.
    def free_vertices(edges, pins):
        fixed = {vertex for i in pins for vertex in edges[i]}
        return len(edges) - len(fixed)

    matching_patterns = run_patterns = 0
    for j in range(4, 13, 2):
        edges = [(i, (i + 1) % j) for i in range(j)]
        for parity in (0, 1):
            for b in range(1, j // 2 + 1):
                for pins in combinations(range(parity, j, 2), b):
                    assert free_vertices(edges, pins) == j - 2 * b
                    matching_patterns += 1

        # Fix xy at position zero. Its two neighboring edges cannot be shared.
        eligible = range(2, j - 1)
        for b in range(1, len(eligible) + 1):
            for shared in combinations(eligible, b):
                n = sum(i - 1 not in shared for i in shared)
                assert free_vertices(edges, (0,) + shared) == j - b - n - 2
                run_patterns += 1
    assert matching_patterns == 238
    assert run_patterns == 677

    # Check the D cancellation and the color-wise refinement at several pins.
    examples = 0
    for degree in (97, 512):
        palette = math.ceil(Fraction(9, 8) * degree)
        rho = Fraction(17, 18)
        for j in (4, 6, 8, 12):
            for b in range(1, j // 2 + 1):
                by_label = [2, 4, 7]
                m = sum(by_label)
                raw = palette * j * (2 * m * j) ** b * degree ** (j - 2 * b)
                raw *= (rho / degree) ** (j - b)
                split = Fraction(palette, degree) * j * (2 * m * j)
                split *= Fraction(2 * m * j, degree) ** (b - 1) * rho ** (j - b)
                assert raw == split and sum(n ** b for n in by_label) <= m ** b
                assert rho ** (j - b) <= rho ** (j // 2)
                examples += 1
    return {
        "exact_cancellations": examples,
        "matching_patterns": matching_patterns,
        "run_patterns": run_patterns,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default=str(Path(__file__).with_name("verification_summary.json")),
                        help="JSON destination (default: alongside this script); '-' uses stdout")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O or PYTHONOPTIMIZE so every assertion is active.")
    report = {
        "status": "passed",
        "parameters": parameter_checks(),
        "path_proposals": path_proposal_checks(),
        "fresh_extensions": fresh_extension_checks(),
        "marked_paths": marked_path_checks(),
        "exact_tree": exact_tree_checks(),
        "tree_supports": tree_support_checks(),
        "overlapping_cycles": overlap_checks(),
        "bipartite_trials": graph_trials(),
    }
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output == "-":
        sys.stdout.write(payload)
    else:
        Path(args.output).write_bytes(payload.encode("utf-8"))
        print("All finite checks passed. Wrote {}.".format(Path(args.output).name))


if __name__ == "__main__":
    main()
