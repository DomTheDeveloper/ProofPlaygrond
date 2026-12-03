# Research results and efficiency map

By **Dom the Developer**. Updated December 2, 2026.

The master connects the recovered RSA research to precise statements, proofs,
cost models and open questions. [Master.lean](Master.lean) is the active import
entry point; [better.lean](better.lean) contains the main efficiency agenda.
Polynomial and linear bit-time factorization of distinct semiprimes, and a
strict improvement over the conventional real L[1/3] reference, remain conjectures.
Their definitions add no mathematical assumptions to the proof system.

The [odd-input reduction](Research/OddReduction.lean) gives a construction
target for polynomial factoring. A three-state machine factors all even
inputs in exactly `2*b - 1` transitions for `b` input bits. A one-transition
dispatcher combines it with any candidate for odd inputs and preserves
polynomial time.

The [interval GCD construction](INTERVAL-GCD.md) implements exact divisor
interval tests using public `N`. It also gives a direct arithmetic reference
that recovers both factors with one modular product, one GCD and one division.
The [threshold recovery](Research/FactorThreshold.lean) still gives exactly
`ceil(b/2)` comparisons when supplied with the exact comparator. For even
input length `2*k+6`, the shorter-side reference comparator costs at least
`2^k` modular multiplications on the first search call. The remaining
construction is a faster uniform interval evaluator and its bit-machine cost.

The [compressed summary analysis](INTERVAL-GCD.md#what-the-compressed-summary-buys)
proves that a single GCD state preserves all future product-GCD observations.
Supplied factors yield every interval summary via two quotient tests, and the
public full-range summary yields the factors. Explicit wheel and block sizes
have a joint width bound even when the wheel is chosen per input.

The [prefix recurrence boundary](INTERVAL-GCD.md#can-the-compressed-state-skip-ahead)
proves that the capped factorial GCD has exact fixed lag q, even with a nonlinear
window update. An autonomous generator requires q+1 reachable states. The
explicit counter attains that bound with the cut q supplied.

The [power-GCD refinement](INTERVAL-GCD.md#recovering-a-factor-after-a-saturated-power-gcd)
uses public modular powers to supply the cut on a structured family. It splits
a saturated exponent exactly when the local orders differ. The replayable
4,096-bit example recovered both prime-certified factors in 25 power-GCD
probes, including the initial saturated probe.

The [Fermat midpoint bound](Research/SeparatedSemiprimes.lean) shows that the
consecutive midpoint scan crosses at least `floor(sqrt N)/24` candidates when
the odd factors satisfy `2*q < p < 4*q`. Applying Bertrand's postulate twice
supplies distinct prime pairs meeting these bounds at arbitrarily large sizes.

The latest [better.lean foundation extension](BETTER-FOUNDATIONS.md) proves
both general discrete/real L13 bridges, the zero-leading equivalence, the real
exponent hierarchy, exponent-zero/polynomial equivalence, attained exact worst
times, and unconditional sublinear output-size exclusions. Its
[integration receipt](audit/better-foundations/verification.json) supersedes
earlier closure counts for the current efficiency agenda; the historical
inventories below retain their original scope.

## 1. Inventory and evidence

The pinned source snapshot is `5a551c3e328ff432b8ea5e566426f34a97748a98`.
The [source manifest](audit/source-manifest.json) preserves **483 RSA Lean
sources and 75 build-metadata files**. The [paper inventory](audit/paper-inventory.json)
lists **80 TeX sources, 272 theorem/lemma/proposition/corollary environments,
and 267 proof environments**. These are
syntactic inventories: repeated statements, proofs, copied bundles and
historical variants do not become distinct mathematical results through counting.
Archival preservation also does not establish fresh compilation.

| Source group | Public theorem declarations | Scope of the count |
| --- | ---: | --- |
| Root RSA modules | 565 | Includes the 337-theorem generalized framework |
| Certified arithmetic sieves | 462 | 445 release theorems plus 17 aggregate-period extensions |
| Reverse multiplication | 617 | The imported Reverse module family |
| Graph core | 184 | 84 correlated-route plus 100 structural-construction results |
| ATLAS moments | 20 | Assignment, aggregation and recurrence results |
| PN recurrence; literal PN costs | 18; 5 | Mathematical orbit and instrumented iterator |
| Constant floors | 16 | Uniform witnesses, identities and conditional upper certificate |
| Hilo; bitmaps | 6; 8 | Query semantics and observation/scan results |
| Prime bridge; pattern agenda | 4; 5 | Predicate equivalences and concrete task specifications |
| Better and its supporting modules | 105 | Machine semantics, rates, comparisons and accounting |
| Quadratic-product OEIS results | 20 | General divisibility, finite prefixes and the universal prime-139 theorem |

The integrated closure freshly compiled **123 modules** and audited all
**2,035 public theorem declarations** with exact returned-name coverage. These
are declaration counts, including helper lemmas and reused foundations, rather
than counts of independent discoveries.
The historical graph count of 182 missed two declarations with inline attributes;
both are included in the current 184-name inventory. The isolated exhaustive
graph package also contains finite results outside this active structural core.
The completed quadratic-product OEIS port has its own [20-theorem receipt](audit/oeis/verification.json).

Use [the final master receipt](audit/master/verification.json) for the integrated
count, exact source hashes, compilation outcomes and axiom coverage. Dedicated
receipts include [certified sieves](audit/certified-sieves/verification.json),
[the efficiency agenda](audit/better/verification.json), and
[the prime bridge](audit/prime-bridge-verification.json). The master pins Lean
4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The final checks
used warnings as errors; observed axioms were only `propext`, `Classical.choice`
and `Quot.sound`.

Seven recovered ATLAS/PN source texts are preserved under
[sources/recovered](sources/recovered/), with hashes and original locations in
[atlas-source-manifest.json](atlas-source-manifest.json). The
[theorem index](audit/theorem-index.json) maps every audited name to its source.

## 2. Generalized sieves, exclusions and compression

[RSA.GeneralizedFramework](RSA/GeneralizedFramework.lean) proves that sound
filters preserve valid candidates. Stable sharing of duplicate tests preserves
the retained list and cannot increase the instrumented predicate-call count.
The ordering matters: keeping a later duplicate can delay a selective filter
and perform more work. A surviving singleton is a genuine witness only with
the stated domain-coverage and existence premises.

Compression results reconstruct the complete original fibres, retaining order
and duplicate occurrences. A representative identifies its fibre; identifying
one original witness needs additional information. Weighted and reuse ledgers
account for supplied preparation and call charges. Fewer calls alone need not
mean less total work, especially when tests have different arithmetic costs.

[Research.CertifiedSieves](Research/CertifiedSieves.lean) supplies the arithmetic
calculus: filtering semantics, normalization, floor identities, interval-atlas
exclusion, periodic certificates, aggregate queries and scoped obstructions.
Local exclusion certificates eliminate a domain when detection, sign and
complete-coverage hypotheses hold. They do not provide missing coverage.

Period lower bounds concern the specified representations. For example, the
aggregate-period extension identifies periods as multiples of a positive odd
modulus under its hypotheses; exact square-discriminant acceptance has no
positive global period. Neither statement rules out every other summation or
factoring algorithm. The [source crosswalk](SOURCE-CROSSWALK.md) preserves these
boundaries and links the original projects.

## 3. ATLAS: exact moments and supplied-parameter evaluation

[AtlasRecurrences.lean](Research/AtlasRecurrences.lean) assigns each of r
components to one of two coordinate products. Its assignment list has exactly
2^r entries, retaining multiplicity, and every pair has product equal to the
product of the components. For every pair of natural exponents,

\[
\sum_{(a,b)\in\mathcal A(u)}a^i b^j
=\prod_h(u_h^i+u_h^j).
\]

This is a general theorem over commutative semirings, without primality or
coprimality assumptions. It yields pure and diagonal moments, first and second
score moments, and aggregation of every supplied finite polynomial. With
Z_k=∏(1+u_h^k), the first score moment is Z_1(p+q). Writing M=∏u_h,
the second is Z_2(p+q)²+2pq(2^rM−Z_2). A nonzero Z_1 in an integral
domain makes the first moment identify the factor sum.

The power-sum recurrence is also proved:

\[
P_0=2,\quad P_1=s,\quad P_{n+2}=sP_{n+1}-NP_n,
\qquad P_n=p^n+q^n\text{ when }s=p+q,\ N=pq.
\]

The instrumented evaluator performs exactly **3n unit ring operations**.
That count excludes operand widths, input/output and the bit cost of arithmetic.
It assumes s is supplied. Computing s, or its identifying moment, from public N
remains a separate task. The explicit expansion tree has 2^(r+1)−1 nodes; this
describes that tree rather than every algorithm computing its aggregates.

The [ATLAS coverage map](ATLAS_SOURCE_COVERAGE.md) separates these results from
unported interval-matrix rank, ordered-state width, grouped higher-moment,
threshold-degree and quantile-error claims. A compact supplied representation
does not establish its efficient construction from N.

## 4. The PN recurrence and its actual iteration cost

[PnScaling.lean](Research/PnScaling.lean) defines an N-only step: increment modulo
N, then replace a proper nontrivial divisor x by N/x. Otherwise retain x. Let
x_t be the orbit starting at zero. For distinct primes p>q, the proved prefix is

\[
x_t=\begin{cases}t,&t<q,\\t+(p-q),&q\le t,\end{cases}
\qquad t<pq-(p-q).
\]

Thus the orbit begins 0,1,…,q−1,p,p+1,… . Writing s=⌊√N⌋ gives the exact endpoint
x_s=s+(p−q). Subtracting s recovers the gap g. The identities
g²+4N=(p+q)² and the sum/gap formulas then characterize both factors.

[PnCosts.lean](Research/PnCosts.lean) proves that literal endpoint iteration
makes exactly **⌊√N⌋ transition calls**, at least q for the stated prime product,
and at least 2^k when q≥2^k. Each call still performs arithmetic. The exact count
explains the poor scaling of this iterator; it does not exclude a faster direct
endpoint evaluator.

The recurrence obstruction is deliberately narrow: scalar homogeneous
constant-coefficient rational recurrences of order k with k+1<q cannot fit all
the specified windows through the first jump. Nonlinear recurrences, different
states and other algorithms remain outside that theorem. A complete two-cycle
description, the six-piece power representation and an exact global periodic
recurrence order are not established by this module.

## 5. Constant floors: uniform witnesses and a conditional cutoff

[ConstantFloors.lean](Research/ConstantFloors.lean), from the
[constant-floor paper](../problems/rsa/papers/constant-floors/paper.tex), proves
that every integer k from **0 through 32** has fixed integers t,d, with d>0,
such that

\[
\left\lfloor\frac{t^2(99p+140q)^2}{d^2pq}\right\rfloor=k
\quad\text{for every }0<q\le p\le2q.
\]

The 33 scale certificates are finite, but the resulting theorem is uniform over
all input sizes. Primality is unnecessary. A separate explicit top witness is
⌊(157p+222q)²/(66²pq)⌋=32. The module also proves the floor-two identity and exact
gap/midpoint remainder identities.

The upper certificate uses rational square-family coefficients A,B,C. It proves
k≤32 from the explicit hypotheses

\[
289A-204B+144C\ge0,\quad A+B+C\le k+1,
\]
\[
4A+2B+C\le2(k+1),\quad204k\le289A+204B+144C.
\]

The first inequality is supplied by a sum of squares; the other three encode
endpoint upper bounds and an interior lower bound at ratio 17/12. Deriving
these inequalities from a premise only about prime pairs requires the separate
density/continuity bridge. The general-ratio spectrum and shared-prefix maximum
are also outstanding. Consequently, the entire paper's sharp-spectrum theorem
is not yet a checked consequence of these results.

The requested “rolling integer special constants” title remains unidentified;
these constant-floor results are the precise source-backed inclusion. This
consecutive spectrum and the PN orbit are different objects, even though both
can be informally described with “0,1,2,3,…”.

## 6. Sawtooth, Hilo and bitmaps

[Hilo.lean](Research/Hilo.lean) recovers a target in [low,low+2^b) with exactly
b threshold queries, assuming `test(t)=true` precisely when t≤target. If each
query's supplied charge is at most C, the query charge is at most bC. Arithmetic
overhead and constructing an efficient N-only comparator remain separate
obligations. A logarithmic query count does not price the oracle.

Sawtooth modules preserve row geometry, indexing and observation results.
Several catalog statements use supplied prime lookups or prime-counting
functions. Their correctness as canonical prime enumerations is not inferred
from the surrounding row identities.

[Bitmaps.lean](Research/Bitmaps.lean) connects packed product rectangles to
observation maps. Scanning a bitmap makes exactly one visit per stored test
result. If two inputs have identical observations but different required
outputs, no decoder using only that observation can always succeed. Transforming
the same observation preserves the collision. A supplied lossless round-trip
decoder implies an injective encoding. These are restricted decoder statements,
not lower bounds for algorithms that retain more information. The clarified
term **“bithaahmaps” means bitmaps** and does not create a separate formal family.

## 7. Graphs, reverse multiplication and transformations

[GraphConsolidation](GraphConsolidation.lean) proves exact representation and
optimality statements for supplied words. For distinct n-bit words differing
in h coordinates, the minimum number of active unary/binary relation tables is

\[
h-1+\left\lceil\frac{n-h}{2}\right\rceil.
\]

A singleton requires ⌈n/2⌉ tables. The executable constructor attains the bound.
Its instrumentation proves at most **2n** inspection/emission events, **3n**
structural units including table materialization, and **4n stored truth-table
bits**. Indices, supplied words and machine-level arithmetic retain their
representation costs. These are linear structural bounds in the stated access
model, not an N-only factoring runtime.

The correlated representation has exactly two satisfying assignments for the
supplied distinct factor words. This is not a claim about ordinary topological
path counts. Constructing factor-revealing labels from N remains open.

[Reverse.lean](Reverse.lean) brings together lifting, affine coordinates,
packing, degree structure, block formulas, partner identities and scoped
obstructions. Where a theorem supplies an operand, residue, branch or label,
that information remains a hypothesis. Correctly reversing a known branch
does not select the right branch from N. Likewise, finite lookup optimality
with precomputed advice is not a uniform asymptotic result.

The consolidated results include factorial shortest-route counts, the all-width
odd modular-partner degree law, exact compatible block families, affine
count/moment identities and product-window certificates. Newton precision
doubling evaluates the partner of a supplied odd operand. Its algebraic
precision law and conditional stage-cost ledger leave the public-N branch
selector and its complete machine-time bound as separate obligations.

## 8. OEIS connections and concrete pattern questions

The [OEIS index](audit/oeis-source-index.json) records **41 recovered identifiers**.
It and the ATLAS coverage map distinguish
source labels, structural identities, finite certificates and general proofs.
A339116 uses the documented row-major and offset conventions; triangular-index
identities are general, while supplied prime lookups need their own correctness
bridge. Binary-run code labelled “A005811-ish” still needs exact convention and
offset verification. The PN gap characterization does not by itself identify
an official raw-endpoint sequence.

[OEISQuadraticProducts.lean](Research/OEISQuadraticProducts.lean) imports the
20 freshly checked quadratic-product theorems. Define the coefficients by

\[
\prod_{k=1}^{n}(1+k\sqrt{-d})=A_d(n)+B_d(n)\sqrt{-d}.
\]

The general theorem factors B_d(n) as its triangular number times an integer
congruent to 1 modulo d. For d≥2 and every positive m, it proves
**m divides the nonzero term B_d(2m)**. The named d=2,3,4,5 specializations cover
the recorded A363410, A363412, A363414 and A363416 divisibility questions.

For the real coefficients, a proved finite-test equivalence supports prefix
certificates through 101, 79 and 197 for the source-associated A363409, A363413
and A363415 lists. Separately, the prime-139 theorem proves
**139 does not divide A_5(n), for every n**. The general theorem and the bounded
list certificates retain their different scopes. No whole-list equality with
the current OEIS database is inferred merely from a label.

[PrimeBridge.lean](Research/PrimeBridge.lean) equates the machine model's divisor
definition of primality with Mathlib's `Nat.Prime`.
[PatternAgenda.lean](Research/PatternAgenda.lean) consequently states endpoint,
gap, factor-sum and first-moment tasks on the exact machine promise. ATLAS
components are fixed before N; a growing component list would need a separate
joint-input specification. Negative endpoint comparisons require a correct
baseline. These are correctness transports, not machine-time reductions.

## 9. The main efficiency questions and remaining work

`Better.MainConjecture` asks for one fixed classical bit-machine with actual
correct halting traces bounded by literal real L_N[1/3,c], where c>0 and
**c³<64/9**. Explicitly, its eventual bound is

\[
T(N)\le C\exp\!\left(c(\log N)^{1/3}(\log\log N)^{2/3}\right).
\]

The machine is fixed before the input, and correctness covers every canonical
distinct-semiprime input. Separate propositions ask for a smaller exponent, polynomial bit
time, linear bit time, and improvements over a named correct implementation.
Pointwise speedup and exact worst-case speedup have separate contracts; the
latter requires an execution attaining the claimed maximum.

First-answer accounting joins actual build, setup, online and verification
traces. Batch accounting charges a reusable prefix once, while application
correctness must justify reuse. Peak-space bounds cover every execution prefix.
The input contains only N, so input-dependent advice is not free.

The checked hierarchy now connects linear, polynomial, smaller-exponent,
every-positive-real and discrete leading-cube targets. The
[foundation extension](BETTER-FOUNDATIONS.md) proves both general analytic
bridges with the same machine and actual executions. In `better.lean`,
`BetterDiscreteL13` is equivalent to `MainConjecture`, and
`ZeroLeadingDiscreteL13` is equivalent to `EveryPositiveRealL13Constant`.
The exact worst-time envelope supplies one common runtime function for the
latter equivalence. Polynomial time is also equivalent, on the same machine,
to some positive exponent-zero real L bound. The charged first-answer theorem
requires no additional analytic bridge premise.

Exact worst times exist and are attained at every nonempty admitted size.
Pointwise speedups transport to these maxima. Arbitrarily long admitted inputs
are proved to exist, so the output-size floor unconditionally excludes every
sublinear runtime envelope in this model. If a correct linear baseline exists,
it admits no uniform little-o speedup; constant-factor improvements remain possible.
The conventional reference is fixed; this package
does not certify an evolving state-of-the-art ranking. Global negative
questions are explicit too, but a restricted-family barrier reaches all
algorithms only after a proof that the family covers every correct machine.

The consequential next obligations are efficient public-input comparators and
selectors, label construction, bit-cost refinements, the missing rank and
six-piece theorems, and exact OEIS conventions.
Each should be discharged with its own statement and cost model. Neither a
successful finite experiment nor a representation-specific obstruction settles
the general efficiency conjecture.

## 10. Constructive contraction boundaries

The [constructive boundary study](CONTRACTION-BOUNDARY.md) extends the numerical
support model behind `Research.ContractionCover`. Its five new modules prove:

- Cardinality layers cover all labels, with exactly `choose(t,w)` labels and
  dimension product `448^t * choose(t,w)^2` in layer w.
- Singleton pieces attain the universal `1792^t <= m^2 R` bound, so its right
  numerical constant cannot be uniformly increased across all piece counts.
- The local quadratic bound has an exact nonnegative pairwise surplus. Equality
  holds precisely for supports whose labels all have the same cardinality.
- For integer budgets satisfying `P(S_i) <= 448^t r_i^2`, every full cover has
  total budget at least `2^t`; the cardinality layers attain that budget.
- First-owner refinement removes overlaps without increasing a monotone piece
  cost. Uniform-cap feasibility is equivalent to disjoint feasibility, allowing
  empty slots and therefore at most m nonempty pieces.
- A mixed support satisfies `64 * 448^t <= 7 * P(S)`. Below that sharp threshold,
  the support must have uniform cardinality and attain its local quadratic bound.
- With unrestricted piece count, a full cover with uniform cap R exists exactly
  when `448^t <= R`.

The accompanying integer program exhaustively checks 65,814 supports and 4,158
partitions in its explicit small domains; 12 separate closed Lean examples check
the executable constructions. The finite optimum values are Python exhaustive
results combined with a Lean-proved cover reduction, not Lean certification of
the Python enumerator. A stronger size-dependent mixed-support inequality is
retained as bounded evidence awaiting its full Lean formalization.

These are finite numerical support results. Matrix-rank identification and
charged evaluator costs remain explicit obligations; no general factoring
runtime lower bound or NFS improvement is inferred from them.
