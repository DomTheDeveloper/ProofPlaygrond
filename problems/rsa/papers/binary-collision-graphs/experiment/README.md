# Exact binary collision diagrams

By **Dom the Developer**.

This fixed experiment constructs exact counting diagrams from **N and a declared variable order only**. It uses all 128 odd moduli from 1 through 255. No factors, totient value, supplied decomposition, or prior answer enters the constructor or count evaluation. The constructor is explicitly enumerative; a compact final graph is not an efficient-construction claim.

## Predicate and representation

For `b = (N-1).bit_length()`, the domain is `0 <= x,y < 2**b`. A truth value is one precisely when `x<N`, `y<N`, and `(x*x-y*y-1)%N == 0`. Padding is false. At N=1 there are zero variables and the one terminal value is one.

The six variable orders are x-then-y, y-then-x, interleaved least-significant bits first, interleaved most-significant bits first, interleaved middle-out, and interleaved outside-in. Blocked orders read each variable most-significant bit first. Middle-out sorts bit positions by distance from the midpoint, breaking ties toward the lower position. Outside-in reads low, high, next-low, next-high, and so on.

The representation is a **canonical layered binary diagram**. Identical ordered child pairs merge only within one layer. Equal-child nodes remain, and evaluation adds both child counts, so two assignments reaching the same child still contribute twice. This convention differs from a fully reduced OBDD that eliminates redundant tests.

Every graph is expanded back into its entire ordered truth vector and compared byte-for-byte with the predicate data. An independently constructed N-only square histogram supplies the count reference. Thus 768 order instances pass both complete function reconstruction and the independent scalar check. These encode 128 predicates, not 768 independent sampled moduli.

## Measured sizes

Reachable layer-state counts include terminals. Ties count toward every tied winner.

| Order | Median states, all 128 moduli | Median states, 46 semiprimes | Tied smallest diagrams among 46 semiprimes |
|---|---:|---:|---:|
| x then y | 186 | 205.5 | 37 |
| y then x | 192.5 | 218 | 12 |
| Interleaved LSB | 323 | 367 | 0 |
| Interleaved MSB | 329 | 372 | 0 |
| Middle-out | 327.5 | 370 | 0 |
| Outside-in | 333 | 391.5 | 0 |

The tested interleavings did not improve the minimum total state count on any of the 46 distinct odd semiprimes. This finite observation is not a theorem about every variable order or larger inputs.

At N=143, x-then-y uses 204 states with peak layer width 25; the interleaved orders use 379–425 states. At N=253 the blocked x-then-y diagram uses 306 states, versus 653–680 for the interleaved orders. Complete layer widths and all cases are saved in `diagram-results.json`.

Only after all graphs and counts are constructed, the program generates small prime labels to check the separate row-cut theorem. Both blocked orders have cut width K+1 on all 46 applicable semiprimes, where

    K = ((p+2+chi_p(-1)) * (q+2+chi_q(-1))) / 16.

The expected rank value comes from that theorem; this is a check of observed cut widths, not a numerical rank computation.

## Charged work and storage

The recorded run contains 4,793,489 distinct padded `(N,x,y)` assignments and 2,796,160 valid-domain pair predicates. Full reconstruction across six orders checks 28,760,934 assignment positions. Compilation visits 28,760,166 child pairs. The histogram references use 16,384 source contributions and 16,384 products.

Truth construction is physically shared by the six orders for the same N. Every hypothetical first-answer record nevertheless charges that truth construction once, along with setup, order rearrangement, graph compilation, and the separate weighted graph count. First-validated costs add complete-function verification, reference construction, and scalar comparison. The shared setup field includes preparing the six order lists, making this a conservative common setup charge. Stage totals are nested and cannot all be added.

The physical batch average `case_wall_ns/6` is descriptive. Amortization for repeated evaluations applies only to the **same compiled N/predicate/order**, and retains construction and storage charges. No construction is assumed to carry over to new moduli.

Logical index quantities include reachable states and transition edges with multiplicity. The auxiliary `index_integer_fields_excluding_containers` counts child references, terminal values, and the root ID only; layer-width metadata, variable-order metadata, and container overhead are not included in that payload metric. It is not a total byte-storage measurement.

The main recorded cases took 7.179726916 seconds. All work through the separate memory stage took 7.598435853 seconds before result assembly and JSON serialization/writing. These are one recorded correctness run's descriptive timings, not statistically repeated performance estimates.

The separate memory probe used N=255 and the interleaved-MSB order, selected because it had the most states among the six diagrams at that modulus. It retained 537 layer states and 1,070 transition edges. The peak was 973,938 traced Python bytes, including fresh truth construction, reordering, compilation, counting, and full reconstruction verification. Existing batch results and the scalar reference were outside tracing. This is neither process RSS nor a worst-case bound across all orders or inputs; the selected modulus is not one of the distinct-prime semiprimes. The probe repeats an existing input.

## Reproduce

Use Python 3.10 or newer; only the standard library is required:

```bash
python3 diagram_experiment.py
```

The program accepts no arguments and overwrites its timestamped measurement record. The JSON includes the exact source SHA-256. No factor recovery or cryptographic-size evaluation was performed.
