# Results and verification receipts

By **Dom the Developer** · December 2, 2026

Companion evidence for
[Exact Degree Laws and Optimal Autonomous Routes for Prime Multiplication](../../papers/reverse-route-followup/).

| Artifact | Contents |
| --- | --- |
| `lean-verification.json` | Authoritative integrated source hashes, theorem inventory, compiler identity, axiom audit, and Lake build |
| `lean-logs/` | Compiler, axiom, and ordinary build output |
| `independent-verification.json` | Solver-independent checks of all stored SAT witnesses, their current-word decoders, and all 32 constant-code Hamming sums |
| `packing/` | Four- and five-bit witnesses, obstruction data, component receipts, and proof explanations |
| `alternative_results/` | Per-encoding bounded solver searches, including the final code-30 witness |
| `solver-model-manifest.json` | Compressed SMT model sizes and SHA-256 hashes, plus hashes of the original uncompressed inputs |
| `degree/degree_theorem.md` | Complete all-width written degree proof |
| `degree/formal_scope.md` | Exact boundary of the degree formalization |
| `degree/exhaustive_degree_audit.json` | All odd targets and inputs at precisions 3–11, 1,398,096 pairs |
| `degree/top_layers.json` | Earlier exploratory top-coordinate measurements |
| `structure/STRUCTURE_NOTES.md` | Modular graph classification, fixed points, and factor-selection limitation |

The integrated Lean receipt supersedes component receipts for the final source
inventory. Component logs preserve the development's earlier verification
stages. A solver's UNSAT report is a computational result; the code-0 and
code-14 obstructions used by the optimality claims also have explicit Lean
proofs.

The strongest finite construction is
`alternative_results/n5_sentinel30/result.json`, also preserved as
`packing/sentinel_30.json`: all 55 distinct prime pairs below 32, 316 active
edges, 371 occupied words, maximum route length nine, and every route shortest.
The top-slot encoding has different routing outcomes at the tested widths:
`alternative_results/n4_sentinel14/result.json` records an UNSAT shortest-packing
search, whereas the five-bit code-30 witness is positive and Lean certified.
The four-bit UNSAT result is computational evidence without a separate Lean
obstruction theorem. All-width validity of the endpoint encoding does not
supply all-width shortest disjoint routing.

Some witness files represent the same domain or encoding from different
verification stages; file counts are not counts of distinct mathematical
families.

Runtime fields record bounded search or verification wall time. They are not
factorization performance benchmarks. The [code](../../code/reverse-route-followup/)
recreates the checks; the [claim register](../../papers/reverse-route-followup/CLAIMS.md)
states the scope of each conclusion.
