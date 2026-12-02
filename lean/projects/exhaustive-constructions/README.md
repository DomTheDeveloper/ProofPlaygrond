# Exhaustive finite bit constructions

By Dom the Developer.

Lean 4.35.0, standard library only. The standalone `ExhaustiveBitConstructions.lean` bundle contains 223 public theorems. Its preserved historical audit covers 221 names; it omitted the two inline `@[simp]` declarations `ModelLowerBound.differing_self` and `ModelLowerBound.common_self`. Both are included in the active master graph audit. Component modules preserve the same proofs and are not additional theorem counts. The master imports 100 structural theorems from this family; the remaining 123 finite enumeration/lookup declarations stay in this isolated project.

```sh
lean -j 1 -DwarningAsError=true -o ExhaustiveBitConstructions.olean ExhaustiveBitConstructions.lean
LEAN_PATH=. lean -j 1 -DwarningAsError=true Audit.lean
```

For two distinct n-bit words differing in h positions, the exact minimum active unary/binary Boolean relation tables is h−1+ceil((n−h)/2). For a singleton word it is ceil(n/2). The constructor is exact and optimal in this explicit local-constraint model. Its structural event count is at most 2n, or 3n including table materialization; stored truth-table bits are at most 4n. Supplied target words are inputs to this constructor.

A separate finite bit-query tree recovers every semiprime below 256 with seven worst-case input-bit queries and 81 internal nodes, with optimality proved among finite bit-query trees on that domain. Its factor table is explicitly precomputed. None of these theorems quantifies over all possible factoring algorithms or supplies efficient factor labels for arbitrary large products.

The standalone bundle and component modules declare overlapping names. Build the bundle and its audit as a separate project. Historical narrative remains in `README.txt`; proof replay is distinguished from prior Python measurements.
