# Perfect-power products

The [Lean 4.35 project](PowerProducts.lean) uses the same candidate and least-value predicates as the July 23 counterexample. It pins Mathlib to v4.35.0. Run from this directory.

```sh
lake exe cache get Mathlib.Algebra.GCDMonoid.Finset Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.Log Mathlib.Algebra.Field.ZMod Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake --wfail build
lake env lean Audit.lean
lake env leanchecker --verbose PowerProducts.General PowerProducts.Radical PowerProducts.Twelve PowerProducts
```

| Declaration in `OeisA343881` | Result |
| --- | --- |
| [`eventual_minimum`](PowerProducts/General.lean) | An explicit prime threshold gives the minimum for every fixed input greater than one. |
| [`original_formula_iff`](PowerProducts/Radical.lean) | The radical formula agrees exactly when all positive prime exponents are equal. |
| `twelve_two`, `twelve_three_minimum`, `twelve_five` | The exceptional values are 27, 18 and 54. |
| [`twelve_from_seven`](PowerProducts/Twelve.lean) | Every prime at least seven has minimum 144. |

[Audit declarations](Audit.lean) · [Paper](../paper.pdf)

[Passing build, axiom reports and kernel replay](https://github.com/DomTheDeveloper/math-playground/actions/runs/46218938332)

## Original counterexample

The [July 23 source](FormalConjectures/OEIS/343881.lean) refutes the predicted value 72. This historical module uses the original Formal Conjectures toolchain.

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach 7db1d1a3347619a7c3f5d0662c43d77ed47e130e
cp -R "$local_sources/FormalConjectures/." "$checkout/FormalConjectures/"
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.OEIS.«343881»'
```
