# Executable integer constructions and sharp compression boundaries

By **Dom the Developer**. December 2, 2026.

## Result and scope

This extends the continuous compression frontier with executable integer
parameter constructions, exact feasibility and minimality proofs, and a sharp
sum-cost boundary. It is a contribution to the master Lean project on PR #324.
The work is published on that PR branch; this does not say the parent master
consolidation has merged into main.

The four normalized charged terms are

\[
 (N/r)^{1/4},\quad r^\theta,\quad B,\quad \sqrt N/(B\sqrt r).
\]

We construct and optimize parameters in this declared model. We do not
implement the missing complete compressed family procedure or factor the test
inputs. An order-finding/setup term and implementation-dependent constants are
outside this four-term objective. Its mathematical bounds alone cannot be
reported as a factoring runtime or an improvement over NFS.

## 1. Exact integer capacity for a rational exponent

For positive integers u,v, write theta=u/v. A common integer budget t is
feasible precisely when some r,B satisfy

\[
 N\le t^4r,\qquad r^u\le t^v,\qquad B\le t,\qquad N\le t^2B^2r.
\]

Define

\[
 R(t)=\lfloor(t^v)^{1/u}\rfloor,
 \qquad C(t)=t^4R(t).
\]

The Lean theorem `feasible_iff_capacity` proves

\[
 (\exists r,B:\operatorname{Budget}(u,v,N,r,B,t))
 \quad\Longleftrightarrow\quad N\le C(t).
\]

The witness is explicit: r=R(t), B=t. Every feasible r is at most R(t),
which proves necessity. For the witness, trial and collision capacities
both equal t^4R(t), which proves sufficiency. `Nat.nthRoot` supplies an
executable root with exact power certificates.

The Python constructor first uses a necessary power boundary, then brackets
and binary-searches this monotone exact capacity. It uses integer arithmetic
throughout. Its returned certificate independently verifies feasibility and
excludes every smaller budget.

### A necessary inequality that is not sufficient

The independent trial/compression and collision/compression proofs both give

\[
 N^u\le t^{4u+v}.
\]

Integer rounding prevents the converse. The formal counterexample uses
u=2,v=3,N=33,t=2:

\[
 33^2=1089\le2048=2^{11},\qquad
 C(2)=2^4\lfloor\sqrt8\rfloor=32<33.
\]

The next budget works: t=3,r=5,B=3. This counterexample lies inside
the original range 0<theta<=1. The algebraic integer model itself also
allows theta>1; tests in that range do not extend the factoring proposition.

### A certificate with no root search in its proof

`power_certificate_optimal` proves feasibility and global budget minimality
from just these four supplied inequalities:

\[
 r^u\le t^v,\quad
 (t-1)^v<(R_-+1)^u,\quad
 (t-1)^4R_-<N\le t^4r.
\]

The Python verifier checks these conditions plus exact current and predecessor
root intervals. For positive t, Python subtraction agrees with Lean natural
subtraction. The theorem's axiom audit uses only `propext` and `Quot.sound`.
This proves the certificate's mathematical implication. The Python program
itself is independently tested; it is not extracted or formally verified code.

## 2. The square-root compression case is completely explicit

At theta=1/2, R(t)=t^2 and C(t)=t^6. Consequently

\[
 \exists r,B:\operatorname{Feasible}(N,r,B,t)
 \iff N\le t^6.
\]

The executable Lean construction is

```lean
def ceilSixthRoot (N : Nat) : Nat :=
  if N = 0 then 0 else Nat.nthRoot 6 (N - 1) + 1

def construct (N : Nat) : Schedule :=
  let t := ceilSixthRoot N
  ⟨t, t ^ 2, t⟩
```

Its budget is exactly ceil(N^(1/6)), including the proved zero case. The
module proves universal feasibility, minimality among all integer parameter
pairs, positivity for positive N, monotonicity, predecessor failure, exact
sixth-power behavior, and the t^6+1 boundary.

| N | Minimum t | Canonical r | Canonical B |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 4 | 2 |
| 64 | 2 | 4 | 2 |
| 65 | 3 | 9 | 3 |
| 729 | 3 | 9 | 3 |
| 730 | 4 | 16 | 4 |

The minimum budget is unique as a number, but its parameter pair need not be.
For N=2,t=2, both (r,B)=(1,1) and (4,2) are feasible. This is a checked
counterexample to transferring continuous exponent-optimizer uniqueness to
rounded integer schedules.

## 3. A sharp sum boundary improves the leading model constant

Minimizing a common cap differs from minimizing the sum. Write the four
nonnegative real costs as x,y,c,d, where x=(N/r)^(1/4), y=sqrt(r),
c=B, d=sqrt(N)/(B*sqrt(r)). Their algebraic relations are

\[
 cd=x^2,\qquad N=x^4y^2,\qquad S=x+y+c+d.
\]

`CompressionSumBoundary` formalizes the algebraic model with these relations
as hypotheses. It proves

\[
 \boxed{59049N\le16S^6}.
\]

The proof has a short exact certificate:

\[
 c+d\ge2x,
\qquad
 4(3x+y)^3-243x^2y=(2y-3x)^2(y+12x)\ge0.
\]

Since S>=3x+y, square the nonnegative cubic inequality to obtain the
sixth-power bound. Equality occurs at c=d=x and 2y=3x. A further theorem
proves that no coefficient larger than 59049 can hold uniformly on the left.

Thus the exact real sum coefficient is

\[
 A=\frac9{144^{1/6}}\approx3.9311120913,
 \qquad S\ge A N^{1/6}.
\]

The balanced max-budget schedule gives coefficient 4. This improves that
normalized leading sum coefficient by about 1.7221977%. The exponent remains
1/6. This percentage is an algebraic comparison, not measured factoring speed.

### An exact integer family

For every positive integer k, choose

\[
 N=144k^6,\qquad r=9k^2,\qquad B=2k.
\]

The four costs are exactly (2k,3k,2k,2k), with total 9k. This attains the
bound, so integrality does not prevent sharpness on an infinite family.

At N=144, the canonical common-cap construction uses (r,B)=(9,3) and its
four integer term ceilings sum to 10. The sharp sum family uses (9,2) and
has exact total 9. The first construction remains correct for its stated
minimum-common-budget objective.

### A rounded construction for every positive input

Set

\[
 k=\left\lceil(N/144)^{1/6}\right\rceil,
 \qquad r=9k^2,\qquad B=2k.
\]

The implementation computes k as ceilSixthRoot(ceil(N/144)), entirely with
integers. The two expressions agree because k^6 is an integer. The proof
uses N<=144k^6 to bound the four term ceilings by (2k,3k,2k,2k). Therefore

\[
 S_{\rm integer\ ceilings}\le9k<A N^{1/6}+9.
\]

This is an asymptotically sharp construction with an additive rounding bound.
It does not assert exact minimum integer sum for every N. For small N, the
additive rounding overhead can outweigh its better leading coefficient.

## 4. Reproducible integer tests

The Python suite uses only the standard library and exact integer arithmetic.
Its minimum-budget oracle enumerates the original inequalities independently
of the root/capacity search. Searching r<=N suffices: replacing r>N by N
preserves the trial and collision bounds for positive integer B,t and reduces
the compression term.

| Check | Passing cases |
|---|---:|
| Floor/ceiling root pairs against incremental reference | 98,316 |
| Minimum budgets versus exhaustive search, N=1..256, ten ratios | 2,560 |
| Term ceilings versus the original four inequalities | 40,960 |
| General capacity thresholds and next input | 320 |
| Sixth-power neighbors | 1,535 |
| General exact-power families | 1,024 |
| Rational-exponent rescalings | 520 |
| Explicit rounding counterexamples | 2 |
| Rejected certificate mutations | 6 |
| Rejected invalid inputs | 15 |
| Exact sharp-sum witnesses | 64 |
| Rounded sum inputs, N=1..4096 | 4,096 |
| Large-integer parameter cases, 64 through 8192 bits | 32 |

The fixed seed is 20261202. The large cases contain arbitrary positive
integers, no supplied factor data, and no factor-recovery output. Their
recorded single-run times are parameter arithmetic measurements, not a speed
benchmark. The test suite also checks the nonunique integer optimum and the
N=144 distinction between cap and sum objectives.

Lean's executable tests separately cover every N=0..4096, 101 pairs
(t^6,t^6+1), and the arithmetic input 10^120+1. Formal universal theorems
establish correctness for all natural inputs; these finite tests additionally
exercise the executable implementation.

Source hashes, version pins, audit records, and full integer case records are
published with the contribution. See
[Lean verification](audit/compression-construction/) and
[integer case records](../problems/rsa/artifacts/compression-frontier/).

## 5. Run the code and proofs

From the repository root, Python 3.10+ needs no third-party packages:

```bash
python3 problems/rsa/code/compression-frontier/compression_schedule.py 65
python3 problems/rsa/code/compression-frontier/compression_schedule.py 33 --theta 2/3
python3 problems/rsa/code/compression-frontier/compression_schedule.py 144 --objective sum
python3 problems/rsa/code/compression-frontier/test_compression_schedule.py --output results/compression-frontier
```

Use Python without `-O`, because the test suite uses assertions. The constructor
itself performs its certificate checks explicitly, independently of assertions.

For Lean, use the checked-out PR branch and its pinned project:

```bash
cd lean
lake exe cache get
lake build Master
lake env lean -DwarningAsError=true Research/CompressionConstructionAudit.lean
lake env lean -DwarningAsError=true --run Research/CompressionIntegerTests.lean
```

Toolchain: Lean 4.35.0. Mathlib revision:
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

The recorded verification freshly compiles the new modules with warnings as
errors and audits every new named theorem. It also freshly checks the Master
entry point against hash-matched historical objects. All 123 historical
source/object records were checked; historical proofs were not all recompiled
in this session. The original 25-theorem frontier receipt remains separate.

| Module | New theorems | Main contribution |
|---|---:|---|
| `CompressionInteger` | 23 | Executable minimum common budget and sixth-root boundary |
| `CompressionIntegerBoundary` | 28 | Rational capacity, power-only certificates, rounding counterexample |
| `CompressionSumBoundary` | 10 | Sharp real sum boundary and attaining natural family |
| `CompressionConstruction` | 14 | Executable rounded sum family and universal certificates |
| Total in this extension | 75 | 100 together with the prior 25 frontier theorems |

The bridge module's `roundedScale_le_iff` proves
roundedScale(N)<=k iff N<=144*k^6. It proves the rounded sum construction's
full cap certificate, positivity, predecessor failure, and exact minimality
of k within this family. It also connects the generic rational predicate
`Budget 1 2` to the square-root predicate `Feasible`. Both executable Lean
constructors therefore have universal correctness proofs.

The bridge's executable tests separately cover N=0..4096, 101 sharp-family
boundary pairs, and 10^120+1. Run them with:

```bash
lake env lean -DwarningAsError=true --run Research/CompressionConstructionTests.lean
```

## Paths forward

The contribution closes the parameter-construction and integer-rounding gaps
in the declared model. It also supplies a sharp normalized sum constant.
The remaining application gap is the complete compressed family procedure and
the proof that its actual costs satisfy the model uniformly, including setup,
arithmetic, degenerate cases and output validation.

Further formal work can generalize the sum theorem to unequal positive cost
coefficients, formalize the generic rational minimum-search program itself,
and characterize the exact integer sum optimum between sharp-family inputs.
Each result should keep its finite-input statement, executable witness and
verification record together. Lowering a conditional model exponent alone
does not establish a faster general factoring algorithm.

## Further verified comparison and general search

The subsequent [Better status report](BETTER_STATUS.md) records a Lean-proved
generic rational minimum-search constructor and its midpoint-query bound.
It also proves the fixed-positive-power obstruction against literal L[1/3]
and extends polynomial-time transport to every real L exponent with
0 < alpha <= 1. The existing L[1/3] bridge on main is preserved. The generic
search correctness obligation listed above is now closed; its full bit-cost
analysis and the factoring-machine goal remain open.
