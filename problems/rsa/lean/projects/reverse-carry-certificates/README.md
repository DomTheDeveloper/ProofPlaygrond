# Carry certificates and verified Euclidean counting

By **Dom the Developer** · December 2, 2026

This Lean 4.35.0 project connects exact multiplication certificates, gcd-based
carry compression, and a verified Euclidean evaluator for the floor sums used
by the existing reverse-route rectangle count. The mathematics uses the
standard library. The local dependency imports the existing `AffineCount`
specification without changing that published source.

The seven mathematical modules contain **60 public theorems**.

The [verification receipt](verification.json) records source hashes, public
theorem coverage, the build and the dependency audit.

## Reproduce

```sh
lake --wfail build ReverseCarryCertificates
lake env lean Audit.lean
python3 verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The verifier rejects unfinished proof constructs and compiler-trusted decision
procedures. It checks that every public source theorem appears in the dependency
audit. Permitted logical dependencies are `propext`, `Classical.choice` and
`Quot.sound`. Source hashes must remain unchanged throughout verification.

## Exact multiplication and complete certificates

Write $p=a+hA$, $q=b+hB$, and $N-ab=h(hD+E)$, with $h\ne0$.
`ReverseCarryCertificates.exact_product_iff_carry` proves

$$
pq=N\iff\exists t\in\mathbb Z:\quad AB=D-t,\quad bA+aB=E+ht.
$$

The general theorem allows a signed carry. Separate theorems establish
$0\le t\le D$ under explicit positive-radix, remainder and nonnegative-word
hypotheses.

For $a=gu$, $b=gv$, with $g,u,v\ne0$, the terminal theorem
`exact_product_iff_reduced_square_certificate` proves equivalence with the
existence of integers $t,s,z$ satisfying

$$
gs=E+ht,\quad z^2=s^2-4uv(D-t),\quad
2vA=s+z,\quad 2uB=s-z.
$$

The two coordinate equations check integrality. A square discriminant alone
is not claimed sufficient.

## Gcd compression at every binary width

For $g=\gcd(a,b)$, every certificate satisfies $g\mid E+ht$. An odd
residue $a$ and binary radix $h=2^r$ imply $\gcd(g,h)=1$. Eligible
carries therefore differ by multiples of $g$, and their weighted sums by
multiples of $hg$.

For a high-word rectangle $[A_0,A_1]\times[B_0,B_1]$, with nonnegative
weights, let $W=b(A_1-A_0)+a(B_1-B_0)$. `binary_box_carry_count` proves
that any strictly increasing list of distinct carries witnessed by this
rectangle has length at most

$$
1+\left\lfloor\frac{W}{2^r\gcd(a,b)}\right\rfloor.
$$

Empty lists and interval endpoints are covered. `narrow_interval_unique`
proves uniqueness for width below $hg$. The bound concerns one specified
cell; it does not bound the number of cells a global search visits.

## A verified evaluator for the existing floor sum

For positive $M$, the imported specification is
$F(n,M,a,b)=\sum_{i=0}^{n-1}\lfloor(ai+b)/M\rfloor$.
`floorSum_normalize` proves exact extraction of signed slope and offset
quotients. With $a_0=a\bmod M$, $b_0=b\bmod M$,

$$
F(n,M,a,b)=\frac{\lfloor a/M\rfloor n(n-1)}2+
\lfloor b/M\rfloor n+F(n,M,a_0,b_0).
$$

For $0<a<M$, $0\le b<M$, put
$y=\lfloor(an+b)/M\rfloor$, $t=(an+b)\bmod M$.
`floorSum_transpose` proves

$$
F(n,M,a,b)=F(y,a,M,t).
$$

The proof handles separately whether increasing the original length crosses
a modulus boundary. `floorSumEval` implements normalization and transposition
by well-founded recursion on the strictly smaller natural modulus.
`floorSumEval_eq` proves equality with the original specification for every
natural length/modulus and signed slope/offset. Modulus zero follows Lean's
integer-division convention.

`rectangleCount_eq_floorSumEval` then identifies the existing exact modular
rectangle count with a difference of two evaluator values, retaining the
positive-modulus and ordered half-open-interval hypotheses. Modular
compatibility still needs the exact product check to establish a factor pair.

## Euclidean stages at large precision

`EuclideanDescent.lean` defines the actual division-step recurrence
$S(m,0)=0$, $S(m,a)=1+S(a,m\bmod a)$ for $a>0$.
The two-step halving theorem gives

$$
a<2^k\implies S(m,a)\le2k.
$$

`euclideanSteps_8192` specializes this universal theorem to 16,384 divisions.
This is a symbolic theorem, not an enumeration or a factorization benchmark.

`FloorSumCost.lean` closes the connection to the actual evaluator. Its counter
follows the same zero-modulus, zero-residue and recursive branches; paired
value/count identities prove the alignment. For positive modulus,

$$
\operatorname{floorSumStages}(M,a)
=1+S\bigl(M,(a\bmod M).\mathrm{toNat}\bigr).
$$

Consequently, for every signed slope,

$$
M\le2^k\implies\operatorname{floorSumStages}(M,a)\le2k+1,
$$

and `floorSumStages_8192` gives **at most 16,385 recursive stages** for modulus at most
$2^{8192}$. These are recursive control stages; each may perform several
arithmetic operations. The theorem does not charge their bit cost.

## Source map

| Module | Content |
| --- | --- |
| [CarryAlgebra.lean](CarryAlgebra.lean) | Product/carry equivalence, sign conditions and complete square certificates. |
| [CarrySpacing.lean](CarrySpacing.lean) | Actual gcd constraint, coprimality, spacing, uniqueness and finite counts. |
| [FloorSumNormalization.lean](FloorSumNormalization.lean) | Signed quotient extraction and terminal cases. |
| [FloorSumRecurrence.lean](FloorSumRecurrence.lean) | Head decomposition and Euclidean transposition. |
| [FloorSumEvaluator.lean](FloorSumEvaluator.lean) | Terminating evaluator, universal correctness and rectangle-count bridge. |
| [EuclideanDescent.lean](EuclideanDescent.lean) | Actual Euclidean division count and its all-width bound. |
| [FloorSumCost.lean](FloorSumCost.lean) | Branch-aligned evaluator stages, exact Euclidean count and the 16,385-stage corollary. |

## Remaining obligations

A full fast factor-recovery result needs a selector that finds a useful cell
with a proved global cost bound. Neither a local carry bound nor a fast modular
rectangle count supplies that theorem. No theorem here selects ordinary
nontrivial factors from `N` alone in polynomial time.

The Lean evaluator is verified against the mathematical specification. This
does not certify a separately published Python implementation. Division-stage
counts also require a separate bit-operation analysis before they constitute
a complete machine complexity theorem.
