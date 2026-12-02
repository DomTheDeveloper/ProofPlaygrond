# Faster Bounded Factor Recovery: shared Lean proofs

By Dom the Developer.

All proofs in this directory are imported by the main [RSA.lean](../../RSA.lean)
entry point, through [RSA/BoundedRecovery.lean](../BoundedRecovery.lean).
The four summary theorems are defined directly in `RSA.lean`.

The package and its main summaries contain **172 public theorems**:
**151 added here and 21 arithmetic certificates ported from the earlier
standalone project**. Lean 4.35.0 checks the proofs using only its standard
library. The [verification receipt](../../receipts/bounded-recovery.json)
records the complete declaration inventory, source hashes, commands, compiler
version and axiom dependencies.

## Main results

| Declaration in `RSA.lean` | Precisely what it proves |
| --- | --- |
| `RSA.bounded_recovery_exact` | Both finite reference procedures, each taking only `N`, return exactly the ordered pair `(p,q)` when `N=p*q`, `p` and `q` are odd primes, `q≤p`, and both factors have the same stated binary width. The width is recovered internally from the bit length of `N`. |
| `RSA.bounded_recovery_square_test_bound` | On every common finite interval for an odd target, the wheel performs no more defined square tests than parity filtering. The count ends at their common first answer, or at the end of the interval if no answer is found. |
| `RSA.bounded_recovery_factor_gap_limit` | Under the same prime-pair promise, if `a>0` and `(a+1)*q≤a*p`, the actual first-answer square-test count `C` of the N-only wheel reference satisfies `2^(n-1) < 3072*a*a*C`. For fixed `a`, this is exponential in factor width for every input satisfying the hypotheses. |
| `RSA.bounded_recovery_cost_envelopes` | The declared affine and box-traversal arithmetic charges obey the two published asymptotic upper envelopes. This statement does not compare actual runtimes. |

The same-width inequalities are `2^(n-1)≤p,q<2^n`. The explicit
`Affine.IsPrime` predicate is the ordinary positive-divisor definition,
`2≤p ∧ ∀d, d∣p → d=1 ∨ d=p`. It is a hypothesis describing valid inputs;
no primality-testing implementation is certified. The proofs also allow
`p=q`; distinctness is unnecessary for these conclusions.

## Correctness and finite work

[Affine.lean](Affine.lean) constructs modular inverses with terminating
extended Euclid, proves the affine carry and row formulas, and covers every
bounded odd operand. No inverse-existence oracle is assumed. Its explicit
row list has length `(M/2)*M`, equal to `M*M/2` for even `M`. Candidate
verification is sound and complete. Public bounds use ceiling division,
`max`, and the integer square root; the true factors satisfy these bounds.
[AffineUniqueness.lean](AffineUniqueness.lean) proves prime-product split
uniqueness and exact output of `Affine.recoverFromProduct N`.

[WheelCoverage.lean](WheelCoverage.lean) proves the ceiling-root start,
safe midpoint stop, finite scan coverage and soundness. Both the wheel and
parity scans return the same first exact certificate. Their square-test
counts therefore refer to the same stopping point. This comparison covers
both success and exhaustion and does not require primality.

[PrimeWheel.lean](PrimeWheel.lean) uses prime-pair uniqueness to identify
that first certificate with the true midpoint. It supplies the N-only
Fermat reference `PrimeWheel.recoverFromProduct`, and connects the
factor-gap bounds to `PrimeWheel.squareTestsFromProduct`. This step matters:
for composite supplied factors, a different factor pair can be found earlier
than their designated midpoint.

For `D=(p+q)/2-ceilSqrt(N)` and `W=D+1`, the number `C` of residues retained
by the fixed 128-wheel through the true midpoint satisfies

\[
W\le256C,\qquad C\le W.
\]

[Periodicity.lean](Periodicity.lean) and [Wheel.lean](Wheel.lean) prove the
exact quotient/remainder count, start-independent full-period density,
bounded density error and these uniform linear bounds. A fixed wheel can
improve a constant factor; it does not change linear dependence on the
midpoint distance.

The full finite examples are also kernel-checked:

- `N=35`: both methods use one square test, disproving universal strict gain.
- `N=8509=127*67`: the wheel uses two square tests and parity uses three.

[Gap.lean](Gap.lean) and [GapCoverage.lean](GapCoverage.lean) prove an
explicit separated-ratio distance bound. The main prime-pair wrapper yields
`q < 3072*a*a*C` and therefore `2^(n-1) < 3072*a*a*C`. An asymptotic reading
holds `a` fixed independently of width. The theorem is conditional for each
input; it does not assert existence of an infinite family of prime pairs.

## Arithmetic model and its limits

Let `L=bitLength(N)`, `m=ceil(L/4)`, and `M=2^m`.
[Costs.lean](Costs.lean) defines the charges and proves explicit bounds:

\[
A(L)=(M/2)L^3+((M/2)M)L^2
\le4\bigl(2^{\lfloor L/4\rfloor}L^3+
2^{\lfloor L/2\rfloor}L^2\bigr),
\]

\[
B(L)=(M/2)\bigl(2+(2m+1)M\bigr)L^3
\le20\,2^{\lfloor L/2\rfloor}L^4\quad(L\ge1).
\]

Thus the model gives
`O(2^(L/4)*L^3 + 2^(L/2)*L^2)` for affine traversal and
`O(2^(L/2)*L^4)` for the predecessor's box traversal. `Costs.IsBigO`
is explicitly defined as eventual constant-factor domination of natural-valued
functions. [Boxes.lean](Boxes.lean) proves the query/witness budget for valid
dyadic partition trees, and `Costs` transfers finite tree-family counts to
the declared box charge.

These theorems establish finite work-count bounds and their consequences
under the declared shared-initialization arithmetic model. **They do not
establish operational cost semantics for the executable Lean references or
the Python implementations.** In particular:

- The affine charge assigns one inverse initialization per prefix. The simple
  Lean correctness reference may recompute that inverse within candidate
  evaluation; a cache/execution correspondence is not proved.
- The wheel's count measures exact square tests. It excludes list construction,
  residue screening, table construction, allocation and other overhead.
- Primitive costs `L^3` and `L^2` are declared arithmetic charges; no machine
  model or implementation-level bit-cost semantics is formalized here.
- A smaller upper envelope alone does not prove a faster underlying algorithm.
  `Costs.upper_bounds_do_not_imply_dominance` supplies a formal counterexample.

The mathematical references have no 32-bit cutoff. The historical experiment
was restricted to `15≤N<2^32`, with the completeness promise of same-width
odd prime factors. Its largest recorded product was
`4,134,093,077 = 64,817 * 63,781`, with 16-bit factors. The identity and bit
lengths are kernel-checked by `Costs.recorded_largest_arithmetic`; the
benchmark's provenance, timings and observed speedups remain experimental
evidence rather than Lean theorems.

## Proof inventory

| Source | Public theorems | Coverage |
| --- | ---: | --- |
| [Main RSA.lean](../../RSA.lean) | 4 | Integrated correctness, comparison, limit and model summaries |
| [Certificates.lean](Certificates.lean) | 21 | Earlier difference-of-squares and affine-step certificates |
| [Counting.lean](Counting.lean) | 6 | Exact finite Boolean counts |
| [Periodicity.lean](Periodicity.lean) | 17 | Periodic decomposition, density and linear bounds |
| [Wheel.lean](Wheel.lean) | 11 | Residue soundness, parity containment, periodicity and concrete counts |
| [WheelCoverage.lean](WheelCoverage.lean) | 27 | Finite search, public bounds, first-answer comparison and examples |
| [PrimeWheel.lean](PrimeWheel.lean) | 17 | Exact prime recovery, N-only adapter and actual-work lower bounds |
| [Affine.lean](Affine.lean) | 27 | Computed inverses, rows, finite candidates and coverage |
| [AffineUniqueness.lean](AffineUniqueness.lean) | 7 | Prime-pair uniqueness and N-only exact output |
| [Boxes.lean](Boxes.lean) | 6 | Valid dyadic-tree query/witness budget |
| [Costs.lean](Costs.lean) | 22 | Bit-width derivation, exact model envelopes and limits of upper bounds |
| [Gap.lean](Gap.lean) | 4 | Explicit separated-ratio distance inequalities |
| [GapCoverage.lean](GapCoverage.lean) | 3 | Computed ceiling-root and designated-prefix lower bounds |
| **Total** | **172** | **151 additions and 21 ported certificates** |

## Reproduce the verification

From [the shared Lean project](../../), with Lean 4.35.0 on the path:

```sh
python3 verify_bounded_recovery.py
```

The script builds the main library, runs both
[Audit.lean](../../Audit.lean) and
[BoundedRecoveryAudit.lean](../../BoundedRecoveryAudit.lean), checks the public
declaration inventory, and rejects unexpected axioms. The latter audit
imports only `RSA`, so it also verifies exposure through the main file.
All dependencies are subsets of `propext`, `Classical.choice`, and
`Quot.sound`. The proof-carrying extended Euclid definition is also audited.
No `sorry`, new axiom, unsafe proof escape, or native evaluation is used.

The [paper](../../../papers/reverse-route-speed/),
[PDF](../../../papers/reverse-route-speed/paper.pdf),
[historical experiment](../../../artifacts/reverse-route-speed/) and its
primary-source references provide the separate empirical and prior-work
context. Theorems about finite arithmetic do not establish historical
priority, novelty, benchmark timing or superiority over all prior methods.
