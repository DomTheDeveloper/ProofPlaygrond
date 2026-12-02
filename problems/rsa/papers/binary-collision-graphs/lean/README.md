# Exact binary splits: Lean verification

By **Dom the Developer**.

`BinarySplit.lean` imports unchanged copies of `CollisionProfile.lean` and
`SquareHistogram.lean`. The new module contains **24 audited theorems**; the
dependencies contain **52**. Lean 4.19.0 with Std is sufficient.

The formal results cover weighted even/odd sum partitions, arbitrary rectangular
four-parity partitions, zero-guard padding, binary cofactoring, and preservation of
duplicate-child multiplicity. The executable quaternary recursion returns the
exact collision count on a padded bit square and certifies **4^bits actual leaf
evaluations**. This is an exact uncompressed recursion, not a compactness theorem.

The principal interfaces are:

- `rectangleSum_four_parities`: every rectangle, with the exact even/odd bounds.
- `rectangleGuard_padding`: extending both bounds preserves a zero-guarded sum.
- `power_two_padding`: power-of-two padding equals the independently defined
  shifted collision count.
- `binaryCount_duplicate_children`: equal child functions contribute twice.
- `binaryCollisionCount_correct`: the actual bit recursion returns that count.
- `binaryCollisionCount_work`: the routine's leaf counter is exactly `4 ^ bits`.

The Python decision-diagram implementation, its state merging, matrix-rank and
graph-width bounds, total bit complexity, and cryptographic-size evaluation are
not formalized by these results.

## Reproduce

```bash
python3 compare_binary.py --lean /absolute/path/to/lean-4.19.0/bin/lean
```

The only option selects the compiler. The input families are fixed. Every run
freshly compiles the three proof modules in an isolated temporary import path,
audits every theorem exactly once, executes `BinaryProbe.lean`, and compares its
values to independent Python integer sums. Warnings are errors; allowed audited
axioms are only `propext` and `Quot.sound`. Source hashes are checked before and
after the run.

The supplied receipt reports 592 distinct collision inputs on moduli 1 through
32, including 528 canonical cyclic classes and 64 extra shifts repeating those
classes. Four count constructions and one leaf counter are compared per input.
Additional fixed families check 169 rectangle inputs, 65 one-dimensional parity
inputs, and 6 duplicate-child inputs. There are **3,440 compared Lean scalars**;
that number is not a count of independent mathematical samples.

The actual values are in `binary-values.json`, the complete receipt is in
`binary-verification.json`, and fresh compiler audits are in the three
`*-audit.txt` files. `theorems.tsv` lists the 24 new theorem audits. Re-running
changes timestamped and timed receipts. No factor-recovery routine or
cryptographic-size run is included.
