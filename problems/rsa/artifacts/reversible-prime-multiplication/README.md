# Verification records

By **Dom the Developer** · December 2, 2026

These records accompany [Reversible Ordered-Prime Multiplication](../../papers/reversible-prime-multiplication/). They verify the stated finite implementations and supplied-factor circuit families. They do not prove the uniform compact width-only conjecture or measure large unknown-factor recovery.

| File | Scope |
| --- | --- |
| `checks.json` | Canonical path-closing permutations, widths 2 through 8 |
| `small-circuits.json` | Actual small NCT gate lists and bounded SMT attempt records |
| `fixed-q3-local-circuit.json` | Exact three-bit carry permutation and BFS synthesis record |
| `fixed-factor-checks.json` | Four linear-size fixed-factor families, exhaustive state checks |
| `known_odd_factor_results.json` | Uniform compiler with supplied odd multiplier, widths 2 through 7 |
| `local_even_completion_results.json` | Local even completion, widths 2 through 7 |
| `component-checks.json` | Independent arithmetic-component and odd-constant checks |

Timing fields are measured single runs. All gate counts used in the paper are upper bounds, with mathematical proofs of the uniform fixed-factor bounds. SMT UNSAT records are not presented as independently certified optimality proofs. Search timeouts are not negative existence results.

The [Lean verification receipt](../../lean/reversible-prime-multiplication/verification.json) records its exact source hash, toolchain, proved finite cases and standard axiom dependencies. Its uniform synthesis cost model remains an explicit external parameter.
