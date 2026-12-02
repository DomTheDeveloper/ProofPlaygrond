# Reverse-route atlas: data and verification

By **Dom the Developer**.

The domain is distinct prime pairs `p > q >= 2`, both below `2^n`, with
`n = 2,...,8`. The same pair at different slot widths is a different instance.

| File | Exact contents |
| --- | --- |
| `route_catalog.jsonl.gz` | All 2,126 width-specific pairs and both masks; each mask defines every shortest route. |
| `all_paths_through_5_bits.txt.gz` | All 1,632,333 shortest paths at widths two through five, explicitly as word sequences. |
| `dags_through_6_bits.jsonl.gz` | Explicit shortest intervals through width six: 54,738 pair-specific vertices and 216,807 edges. |
| `summary.json` | Counts, distance histograms, and modular-lift checks. |
| `worked_143.json` | All six routes and the complete interval from 143 to packed endpoint 219. |
| `sweep_order_audit.json` | RTL, LTR, middle-out, and outside-in audits through width eight. |
| `order_search.json` | All bit permutations at widths three and four; every successful order saved. |
| `positive_schedule.json` | The complete 17-edge current-word-only decoder for three-bit products. |
| `low_bit_equations.json` | All 21,840 modular partner cases through precision eight and exact degree vectors. |
| `anf_audit/` | Sparse equations, lower-degree inconsistency certificates, and held-out predictions. |
| `polynomial_audit/` | Exact rational interpolation and ordinary-polynomial proof notes. |
| `reproduction.json` | Actual code-rerun outcomes, measured time, and stated unmeasured resources. |
| `lean-verification.json` | Published Lean source hashes, compiler identity, build outcomes, and axiom audit. |
| `reverse_route_patterns.txt` | Original report, preceding the additional formal proofs and complete schedule search. |

The explicit path file has `>JSON` block headers. Each following row is
`hexadecimal_flip_order|comma_separated_word_sequence`; bit zero is on the
right. For example, `246|143,139,155,219` gives every vertex and edge.

For a record with mask support `B`, the complete shortest interval has vertices
`N XOR sum(2^i for i in S)` for all subsets `S` of `B`, and edges adding one
missing coordinate. This describes all paths exactly without expanding the
factorially large families. These are separate endpoint-pair intervals;
their edge union is not automatically an unambiguous decoder.

Rebuild with the [code runner](../../code/reverse-route-atlas/). The
[paper](../../papers/reverse-route-atlas/) separates checked theorems,
written proofs, finite measurements, and conjectures.
