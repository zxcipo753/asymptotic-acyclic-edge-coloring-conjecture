# The asymptotic acyclic edge coloring conjecture

Qian Peng and Peiwei Wu · December 9, 2026 · Version 1.0.0

For every $E>0$, every finite simple graph of maximum degree at most $D$ admits an acyclic edge coloring with at most $(1+E)D$ colors once $D$ is sufficiently large in terms of $E$. In particular, the acyclic chromatic index has leading term equal to the maximum degree. The conjectured additive bound of two extra colors remains open.

[Read the preprint (PDF)](asymptotic_acyclic_edge_coloring.pdf) · [LaTeX source](asymptotic_acyclic_edge_coloring.tex) · [Citation metadata](CITATION.cff)

## Proof

An assignment specifies a color for one edge. The proof samples assignments and removes those on short cycles of their incidence graph. On the resulting local trees, a synchronous selection rule equalizes the probability of accepting each remaining assignment.

The main estimate bounds the probability of prescribing both colors and blank edges in the same partial coloring. Each specified edge pays its own probability factor, even when one color occurs repeatedly. This makes it possible to count intermediate bichromatic cycles through a vertex and squares that could be closed when blank edges receive fresh colors. The last recoloring eliminates long cycles by an explicit application of Bernshteyn’s Local Cut Lemma.

Correspondence goes to Qian Peng at qianpeng@student.unimelb.edu.au. The 2020 Mathematics Subject Classification is 05C15 (primary) and 05D40 (secondary). [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

## Finite verification

The standalone Python program requires Python 3.8 or later and uses only the standard library and one thread. The theorem and its asymptotic probability estimates are proved in the manuscript. [Verifier](verify_asymptotic_acyclic_edge.py) · [Recorded results](verification_summary.json)

| Check | Scope |
| --- | --- |
| Exact tree law | All 78,125 outcomes on a seven-assignment, two-round incidence tree. Integer weights reproduce 14 selection marginals, 20 directed willingness probabilities, and the factorizations for three and four prescribed centers. |
| Branch supports | 27,300 center pairs on 300 seeded trees. The checks include the shortest admissible distances for each pair of center types and the raw time retained by a blank job. |
| Finite counts and inequalities | Fresh tree attachments, local correlations on paths, overlapping marked witnesses, shared-edge cancellation, palette budgets, and thresholds for the long-cycle recoloring. |
| Complete bipartite samples | Five seeded samples on the complete bipartite graph with 80 vertices per side, tested with incidence pruning cutoffs 6 and 110. At the shorter cutoff, 759 to 890 alternating-square factors survive per sample. At the longer cutoff all square factors disappear in these samples. Every output is checked directly for properness and bichromatic squares. |

To regenerate the summary, run the command below in this directory.

```sh
OMP_NUM_THREADS=1 python3 -B verify_asymptotic_acyclic_edge.py
```

To compare a new run byte for byte with the recorded JSON without creating a second file, use standard output.

```sh
OMP_NUM_THREADS=1 python3 -B verify_asymptotic_acyclic_edge.py --output - | cmp verification_summary.json -
```

## Building the paper

The LaTeX source contains both TikZ figures and the bibliography. Build it with Tectonic.

```sh
tectonic asymptotic_acyclic_edge_coloring.tex
```

## License

The manuscript, figures, documentation and verification summary use Creative Commons Attribution 4.0 International. The Python verifier uses the MIT License. [License terms](LICENSE)
