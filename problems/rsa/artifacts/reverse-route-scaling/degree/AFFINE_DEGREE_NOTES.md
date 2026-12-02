# Actual ANF degree through the sign-coordinate change

Author: Dom the Developer

## Result

The input coordinate change

`shear m (v,s) = (if s then cubeNot m v else v, s)`

preserves the exact ANF rank of every Boolean function on `Cube (m+1)`.
Here `cubeNot` complements every coordinate, so the higher coordinates are
changed from `v_i` to `v_i XOR s`. The map is its own inverse.

The main scalar theorem is
`ReverseRoutes.DegreeBridge.rank_anf_shear`. It has no degree-bound
hypothesis. Its ANF is the existing actual transform `Degree.anf`, and its
rank is the existing rank of the complete squarefree coefficient tree.
No abstract recurrence is substituted for the Boolean function.

## Coefficient proof

Write a polynomial in its final variable as `P(v,s)=A(v) XOR s*B(v)`.
Let `T` substitute coordinatewise NOT into its argument. Direct evaluation
gives

`P(shear(v,s)) = A(v) XOR s*(A(v) XOR T(A)(v) XOR T(B)(v))`.

The Lean proof establishes the required facts on actual coefficient trees:

1. `polyXor` evaluates to Boolean XOR, and its rank is at most the maximum
   of its two input ranks.
2. `polyTranslate` evaluates to substitution of `cubeNot`. Its rank cannot
   increase, and its involution proves exact rank preservation.
3. `difference P = P XOR polyTranslate P` has rank at most `rank P-1`.
   This is the usual degree drop of a translation finite difference, with
   the rank convention correctly handling constants and the zero polynomial.
4. The displayed shear formula therefore cannot increase rank: the finite
   difference compensates for multiplication by the final variable.
5. Applying the same bound twice, using the shear involution, proves equality.

The evaluation identities are proved for arbitrary `Poly n` and `Cube n`.
`eval_injective` and the exact `anf`/`eval` inverse identities then transfer
the coefficient result to every actual Boolean function.

## Files and audit

- `AffineCoordinates.lean` defines `cubeNot` and `shear` and proves both
  involutions. It contains two theorems.
- `AffineDegree.lean` proves the coefficient operations, finite-difference
  bound, and exact scalar invariance. It contains 25 theorems.

Both modules compile with Lean 4.35.0. The audit of all 27 theorems reports
only `propext` and `Quot.sound`. There are no additional axioms, unfinished
proofs, `native_decide`, or `bv_decide` calls. The exact source hashes are
in `affine_scalar_manifest.json`; the full output is in
`affine_scalar_axioms.log`. These source files are frozen after this audit.

## Connection to the full modular-partner theorem

The separately owned and compiled `AffineVector.lean` lifts the scalar
result coordinatewise to `vectorRank` and `vectorDegree`. It also proves
output-shear invariance, using the XOR-rank bound and the output shear's
involution. Appending the sign coordinate `c XOR s` gives exact degree
`max 1 (vectorDegree f)`.

Thus its theorem `vectorDegree_conjugated_append` proves

`degree (shear ∘ ((v,s) ↦ (f(v), c XOR s)) ∘ shear)
 = max 1 (degree f)`.

`AffineNormalization.lean` supplies the independently proved arithmetic
identity connecting this conjugate to the actual odd modular-partner map.
`OddPartnerDegree.lean` combines those identities with the unconditional
degree law of the actual principal map. The scalar proof here therefore
closes the coordinate-change gap without assuming the desired final bound.

These results concern algebraic degree of the modular-partner map. They do
not construct a factor selector or prove a general computational lower bound
for factoring.
