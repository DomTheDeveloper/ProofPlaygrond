# Exact decision criteria for fast factor recovery

**Dom the Developer**

This extension proves a precise conditional route from certified arithmetic
information to witness location. The decisive quantity counts actual divisors.
It is distinct from the modular-survivor counts in the preceding experiments.
The proofs do not construct an efficient evaluator for that quantity and do not
establish an unconditional fast factoring algorithm.

The completed [evaluator audit](EVALUATOR_AUDIT.md) now supplies finite affine
block exclusion certificates and an infinite constructed family, while proving
the precise limitations of equal-quotient grouping and harmonic substitution.
It also proves a block-size restriction, with a stated explicit-cover record
bound. An efficient implicit aggregate or a different representation remains
a separate obligation.

## 1. A public expression with the exact threshold information

For a positive integer N and finite set I of natural indices, define

\[
F_N(I)=\sum_{d\in I}\left\lfloor\frac Nd\right\rfloor,
\qquad C_N(I)=\#\{d\in I:d\mid N\}.
\]

The ordinary application uses positive indices. The Lean statement also permits
index zero under natural division's convention; it contributes zero when N is
positive. All differences below are taken in the integers.

[DivisorBoundary.lean](DivisorBoundary.lean) proves

\[
\boxed{F_N(I)-F_{N-1}(I)=C_N(I).}
\]

For each positive denominator, the quotient rises by one exactly when that
denominator divides N. Summation therefore counts divisors exactly, with no
probabilistic estimate, density assumption, or modular false positive. Zero
difference is equivalent to no divisor in I; positive difference is equivalent
to an actual divisor in I. Properness is enforced by the choice of I.

For distinct primes p<q, N=pq, and t²≤N, the only possible divisor in the closed
interval [2,t] is p. Thus the terminal boundary theorem gives

\[
\boxed{F_N([2,t])-F_{N-1}([2,t])=
\begin{cases}0&t<p,\\1&t\ge p.\end{cases}}
\]

The boundary case t=p is included. The definitions of the two sums use only N
and the supplied interval. The factors occur in the proof of their information
content. This is a classical quotient identity and its formalized consequence,
not a claimed new efficient evaluation method.

For the small supplied example N=221=13·17, the exact values are:

| t | F_221([2,t]) | F_220([2,t]) | Difference |
| --- | ---: | ---: | ---: |
| 5 | 282 | 282 | 0 |
| 12 | 460 | 460 | 0 |
| 13 | 477 | 476 | 1 |
| 14 | 492 | 491 | 1 |

These values illustrate the closed-endpoint transition. They were evaluated
directly for this bounded check and are not a fast-evaluation benchmark.

## 2. The required accuracy concerns the paired difference

Suppose an independently justified procedure supplies rational values U,V with

\[
U=F_N(I)+c+e_+,
\qquad V=F_{N-1}(I)+c+e_-.
\]

The common bias c cancels exactly:

\[
(U-V)-C_N(I)=e_+-e_-.
\]

Consequently the sufficient precision condition is

\[
\boxed{|e_+-e_-|<\tfrac12.}
\]

Neither individual approximation needs a small absolute error when their shared
error is independently shown to cancel. Under the displayed condition, the
integer count is uniquely determined, and

\[
C_N(I)=0\iff |U-V|<\tfrac12,
\qquad C_N(I)>0\iff |U-V|>\tfrac12.
\]

For the distinct-prime prefix, this decides the smaller-prime threshold. The
formal bridge is in [CertifiedDivisorDecision.lean](CertifiedDivisorDecision.lean),
using [CharacterApproximation.lean](CharacterApproximation.lean).

This precision condition does not prove that producing U,V and their certificate
is inexpensive. Since the difference is an integer, such a certificate supplies
enough information to recover the exact count. It is an explicit target for an
evaluator, not a proof that the underlying counting problem became easier.

The strict inequality is essential for a uniform decision guarantee. Estimate
1/2 at allowed error 1/2 fits both integer counts zero and one. A classifier
given only that estimate cannot choose correctly in both cases.

### Retain endpoint information when it is available

If two integer prefix values are each approximated with strict error below 1/2,
each integer is uniquely determined. Their difference is consequently exact.
Subtracting estimates first can discard that useful integer information.

The Lean counterexample uses estimate pairs (5/4,3/4) and (3/4,1/4). Both
estimated differences equal 1/2, while the uniquely determined integer pairs
are (1,1) and (1,0), with differences zero and one. Every individual error is
1/4. The independent finite checker uses an equivalent increasing-prefix
example with scale-four estimates (3,5) and (1,3).

Separate strict quarter-unit residual bounds are sufficient after subtraction
by the triangle inequality. They are stronger than necessary when both
individual integer certificates are retained.

## 3. What the character-sum results supply

The existing exact identity for a finite coordinate index set is

\[
2A=L+S+Z,
\]

where A counts accepted modular coordinates, L is the number of indices, S is
the incomplete quadratic-character sum, and Z counts zero discriminants.
Repeated coordinates retain their index multiplicity.

The new precision results prove the following implications with Z exact:

| Supplied certified information | Conclusion |
| --- | --- |
| Lower bound ℓ≤S with L+ℓ+Z>0 | A>0 |
| Upper bound S≤u with L+u+Z<2 | A=0 |
| Approximation with $\lvert\widetilde S-S\rvert<1$ | A=0 iff L+S̃+Z<1; A>0 iff L+S̃+Z>1 |
| Absolute bound $\lvert S\rvert\le B$ with B<L+Z | A>0 |

The doubled-count lattice has spacing two, explaining the strict unit-error
threshold. Allowing inclusive error one admits ambiguity between doubled
counts zero and two. The module proves that no zero classifier receiving only
that estimate can resolve every such case.

These are modular-acceptance results. They do not turn a modular survivor into
an integer-square witness or a proper factorization. The exact divisor-boundary
identity above is a separate way to obtain a genuine-witness predicate. The
generic interval-location theorem requires genuine-witness decisions or a
separately proved equivalence between the accepted and genuine predicates.

A bound can be sufficient without unit accuracy when it already certifies
one side of the decision. However, a uniform guarantee for sparse zero-versus-one
counts must be decisive on the small-count cases as well. A useful full-field
character identity cannot simply be substituted for an incomplete interval sum.

## 4. Certified interval decisions imply logarithmic location depth

[IntervalDecisionCost.lean](IntervalDecisionCost.lean) describes a mathematical
trace of supplied decisions on dyadic intervals. Its terminal constructor carries
no witness premise. Correctness is derived from the answer specification and
initial existence, so a valid terminal witness is not assumed into the trace.

For a domain of size M, pad to a power of two with non-witnesses. The completed
theorem gives exactly

\[
d=\lceil\log_2 M\rceil
\]

interval decisions, represented by `Nat.clog 2 M`. Initial nonemptiness suffices
to locate one witness. Initial uniqueness additionally identifies the unique
original witness. All recorded queries lie inside the original padded domain.

The correctness specification concerns actual witness nonemptiness on every
queried interval. An exclusion test whose answer can mean "unknown" is not that
specification. In particular, a positive upper bound on possible witnesses is
not a certificate of existence.

The exported `CertifiedIntervalDecisions` premise specifies the supplied answer
function correctly on all dyadic intervals, not merely on the realized path.
The work bound is restricted to queries inside the original padded domain.
No theorem weakening the correctness premise to path-local answers is claimed.

The module proves a two-point counterexample: the genuine witness is 1, while
a necessary filter accepts both 0 and 1. The filter has a positive survivor
count on the wrong singleton {0}. Branching on that fact would lose the witness.

No executable recovery driver or arithmetic decision implementation is added.
The result is a completed conditional correctness and trace-length theorem.

## 5. The full cost implication

Every recorded interval decision has supplied setup, evaluation, certificate
verification, and branch-bookkeeping charges. The exact declared work also
includes construction B, instance setup S, terminal verification V, and output O.
If every relevant decision is bounded by Q, the formal theorem gives

\[
\boxed{T\le B+S+\lceil\log_2 M\rceil Q+V+O.}
\]

The setup charge includes any work needed to establish or process the initial
certificate. The cost bound applies to relevant queries inside the padded domain;
it makes no assertion that the charges are small or that they already model
machine operations. Construction workspace, index storage, and peak storage
remain separate obligations. This extension formalizes work, not a new space
bound.

For the promised distinct-prime case, M is at most on the order of √N, so the
number of decisions is O(log N). The following is the conditional complexity
consequence in an ordinary binary bit-cost model:

**If** a uniform procedure produces the required genuine-divisor decisions and
certifies them in polynomial time in n=bitlength(N), with polynomial-size query
data and polynomial construction, setup, output, and verification costs, **then**
the resulting promised-semiprime recovery has polynomial total time.

The Lean results verify the arithmetic implications and the abstract supplied-
charge bound. They do not implement that procedure or mechanize its bit-cost
adequacy. Directly summing all denominators still has a number of terms on the
order of √N, exponential in n. The identities alone do not improve this cost.

One-time precomputation can be amortized only across a declared workload for
which its data is reusable. An input-specific divisor table must be rebuilt or
otherwise charged for each new target. Infinite or uncharged tables are not
uniform polynomial-time algorithms.

## 6. Completed finite checks

[decision_checks.py](decision_checks.py) performs **31,052** exact finite checks,
including 8,320 pointwise quotient identities, 5,248 prefix identities, 5,248
paired-error cancellations, 5,248 paired-error decisions, and 711 semiprime
threshold checks across 55 supplied distinct-prime pairs. The largest generated
product is 899. Character-precision checks use exact rational arithmetic, and
explicit controls test the sharp error endpoints, loss of endpoint information,
the positive-target hypothesis, and necessary-filter ambiguity.

These are independent finite consistency checks. They supply no evaluator
timing or factor-recovery benchmark. The universal statements are checked by
the pinned Lean kernel, with a public-declaration axiom audit and source hashes
recorded by [verify.py](verify.py). [Decision receipt](receipts/decision-checks.json)
· [Integrated verification](receipts/verification.json).

## 7. Literature context and novelty scope

Reductions from arithmetic information to factorization are established research.
Bach, Miller, and Shallit's *Sums of Divisors, Perfect Numbers and Factoring*
(1986) proves randomized polynomial-time recovery from the ordinary divisor sum.
[Primary paper](https://www.cs.cmu.edu/~glmiller/Publications/Papers/BMS86.pdf).

Shunia's November 25, 2026 preprint states a deterministic polynomial-time
equivalence between abundance decisions and complete factorization, with explicit
oracle-query and input-length bounds. Its oracle is a premise; the statement
does not provide an unconditional efficient abundance decider. This work checked
the statement, not the entire imported proof.
[Primary preprint](https://arxiv.org/abs/2611.34242).

The contribution here is the completed formal connection among an exact divisor
boundary, sharp decision precision, certified interval traces, and explicit
supplied costs. No priority claim is made for the classical identities, generic
binary decisions, or integer rounding facts. The remaining computational premise
is an independently efficient, certified evaluator for the genuine-divisor
decision. The formalization exposes that premise without claiming it has been
proved.
