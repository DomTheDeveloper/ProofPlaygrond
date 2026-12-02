# Compressed affine-block counts: formal scope

By **Dom the Developer** · December 2, 2026

The four modules contain **32 public theorems**, compiled with Lean 4.35.0
and the standard library. The component verifier freshly rebuilt the five
unchanged dependencies from the published reverse-route projects, compiled
all four new sources, and audited all 32 public theorems. Compilation and
audit produced zero warnings. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the axiom dependencies.

| Module | Public theorems | Scope |
|---|---:|---|
| `AffineCount.lean` | 12 | Exact residue indicators, finite-list cardinality, affine rectangle formula, positivity/witness equivalence, exclusion, and splitting. |
| `AffineMoments.lean` | 5 | Exact weighted indicator sum, first-coordinate moment formula, and singleton extraction/uniqueness. |
| `ProductWindows.lean` | 7 | Signed narrow-window certificate, exact-product condition, and the full-grid window collapse theorem. |
| `BlockRectangles.lean` | 8 | Connection to the original compatible multiplication block, its exact count, and conditional exact-product recovery from a singleton rectangle. |

## Exact count formula

For `M>0`, `0<=s<=t<=M`, arbitrary signed `A,B,l`, and `n>=0`, let

- `u=l+i`, with `0<=i<n`;
- `v=(A+B*u) mod M`;
- `C` be the number of those indices satisfying `s<=v<t`.

Define the mathematical specification

`F(n,M,a,b) = sum_{0<=i<n} floor((a*i+b)/M)`.

The checked formula is

`C = F(n,M,B,A+B*l+M-s) - F(n,M,B,A+B*l+M-t)`.

The proof starts with the pointwise indicator identity

`[s<=x mod M<t] = floor((x+M-s)/M) - floor((x+M-t)/M)`.

`intervalCount` is the actual length of a filtered list. Thus the right side
is proved equal to a cardinality; the code does not merely define a floor
sum and call it a count. Endpoints are half-open and threshold `t=M` is
permitted. Because `M>0`, Lean integer division agrees with mathematical
floor division, including for negative dividends and coefficients.

`rectangleCount_pos_iff` proves exact existence of a compatible index, and
`rectangleCount_zero_iff` proves exact exclusion. `rectangleCount_split`
proves that a split in the first-coordinate interval preserves the total.

## First moment and singleton extraction

Let

`G(n,M,a,b) = sum_{0<=i<n} i*floor((a*i+b)/M)`.

Let `S` be the sum of actual first coordinates `l+i` over the compatible
indices. The checked identity is

`S = l*C + G(n,M,B,A+B*l+M-s) - G(n,M,B,A+B*l+M-t)`.

If `C=1`, `rectangleCount_one_extract` proves there is exactly one matching
index `i` and `S=l+i`. This is a conditional extraction identity, without
requiring a bit-by-bit search once the exact count and moment are supplied.
It does not prove that a useful singleton rectangle can be found cheaply.

The formal `F` and `G` definitions are finite-list specifications. Their
Euclidean implementations and bit-cost bounds are separate algorithmic
work, not operational Lean theorems in these files.

## Connection to reverse multiplication

Use the published notation `M=2^m`, odd `p`,
`q=partner(N,m,p)`, and `c=(N-p*q)/M`. Set

`A=partner(c,m,p)`, `B=partner(-q,m,p)`.

Then `partnerBlock_affine` proves

`partnerBlock(N,p,m,m,u) = (A+B*u) mod M`.

The theorem `doublingRectangleCount_floor_formula` therefore counts the
actual compatible multiplication blocks from the preceding publication.
For the interpretation as canonical `m`-bit high blocks, use the separate
bounds `0<=l<=l+n<=M` and `0<=s<=t<=M`. The count identity itself is more
general and permits signed first coordinates.

`singleton_doubling_box_exact` proves an ordinary integer product equality
for the moment-selected block under explicit hypotheses:

1. The supplied rectangle has count one.
2. Its factor-coordinate lower bounds are nonnegative.
3. `N` lies between its lower-corner and upper-corner products.
4. The difference of those corner products is strictly below `M^2`.

The modular product congruence is derived internally from the original
partner-block correctness theorem. Nontriviality follows separately if the
factor lower bounds are at least two. No primality claim is included.

## What the product-window restriction proves

For `M>0`, `P0>=M`, `Q0>=M`, and integer spans `du,dv>=0`, the diameter is

`(P0+M*du)*(Q0+M*dv)-P0*Q0`

`= M*Q0*du + M*P0*dv + M^2*du*dv`.

If it is smaller than `M^2`, then `du=dv=0`. Equivalently, both grid side
lengths of a nonempty box are one. The narrow-corner-window certificate
therefore cannot aggregate multiple full-grid rows or columns in this
regime. This statement concerns the full rectangular corner envelope;
it does not restrict sharper bounds using only occupied affine-graph
points, other compressed sets, or arbitrary factoring algorithms.

## Verification

Run `verify_component.py --lean /path/to/lean-4.35.0/bin/lean --rsa /path/to/problems/rsa`.
The verifier writes `verification.json` and `verification-logs/`, including
the complete public axiom audit. It checks the reused source hashes against
the previous integrated publication receipt and does not modify those sources.

Efficient global rectangle construction from `N` alone, a polynomial-time
factor selector, and a large-width current-word routing construction remain
outside the proved statements.
