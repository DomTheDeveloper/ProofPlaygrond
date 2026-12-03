# Better.lean: construction, boundary, and verification status

Author: Dom the Developer

Date: December 2, 2026

## Result

We have not established a factoring algorithm faster than the state of the art.
Better.MainConjecture and its negation remain open.

This contribution adds 51 named theorem declarations: 45 across four proof
modules and six central interface declarations. That count includes helper
lemmas, interface aliases, and independent proof routes. The substantive
additions are an executable minimum-budget parameter construction, a proved
fixed-power obstruction against literal L[1/3], and an exact distinction
between two numerical reference thresholds.

**Publication status: draft.** The exact earlier source checkpoint compiled,
passed a 69-theorem audit, and passed 4,112 integer grid cases plus two special
examples. The reconciled current-main version has not completed its fresh
84-theorem replay. The first compile timed out after 240.047 seconds with no
diagnostic; an import-only smoke test also timed out. A subsequent retry was
interrupted and its process session became unavailable. The execution
environment then became unavailable.

The eight historical Lean source files were recovered and matched against
their previously recorded SHA-256 hashes. They are included in the
[verified checkpoint](audit/better-comparison/verified-checkpoint/README.md).
The [verification summary](audit/better-comparison/verification-summary.json)
separates observed earlier successes from the incomplete current-main replay.
Detailed raw local transcripts could not be uploaded after the environment
loss; the summary is a recovery record, not a raw compiler log.

## What a positive answer must prove

The main target requires one fixed deterministic finite-control bit machine,
chosen before its input, that halts correctly on every admitted canonical
binary encoding of a product of two distinct primes. It receives the input
bits and must output the ordered factors.

For some fixed positive constant C, and all sufficiently long admitted inputs,
the actual successful execution must satisfy

\[
\operatorname{steps}(N)\le
C\exp\!\left(c(\log N)^{1/3}(\log\log N)^{2/3}\right),
\qquad 0<c,\qquad c^3<64/9.
\]

The assertion contains actual executions and all-input correctness. A
parameter schedule does not supply this witness. Comparing two loose upper
bounds does not establish that one implementation is faster than another.

The conventional coefficient is a named target. It does not automatically
track the latest literature. The repository separately defines comparisons
against a named correct baseline machine and comparisons of attained
worst-case execution times. Heuristic, randomized expected-time, amortized,
and deterministic worst-case claims have different contracts.

## Construction: an exact integer minimum

[CompressionSearch.lean](Research/CompressionSearch.lean) provides executable
binary search and proves its result globally minimal within the stated
integer budget model.

For natural parameters u>0 and v, let

\[
R(t)=\left\lfloor\sqrt[u]{t^v}\right\rfloor,\qquad Q(t)=t^4R(t).
\]

The four budget constraints are

\[
N\le t^4r,\qquad r^u\le t^v,\qquad B\le t,\qquad
N\le t^2B^2r.
\]

Their exact feasibility condition is N<=Q(t). Necessity follows from
r<=R(t) and N<=t^4r. Sufficiency is constructive: choose r=R(t) and B=t.
The first and fourth inequalities then coincide, and the other two follow
from the integer-root certificate.

The constructor searches for the least successful t in the finite bracket
[0,N]. The proof supplies the successful upper endpoint; it does not assume
an oracle for finding a bracket. Zero input has an explicit zero-budget
branch.

For positive inputs, the returned parameters are positive. Every preceding
budget fails, and every feasible alternative has budget at least the returned
one. More precisely, the published theorem proves

\[
(\exists r,B:\operatorname{Budget}(u,v,N,r,B,t))
\quad\Longleftrightarrow\quad
\operatorname{construct}(u,v,N).\operatorname{budget}\le t.
\]

On exact-power inputs,

\[
\operatorname{construct}(u,v,k^{4u+v}).\operatorname{budget}=k^u.
\]

The generic binary-search proof maintains a failing lower endpoint and a
successful upper endpoint. The interval difference decreases at every
recursive step. At adjacent endpoints, monotonicity yields global
minimality. Lean checks termination using that natural-number difference.

The program also records midpoint queries. If N<=2^k, it makes at most k
midpoint capacity queries. This is a query count. The bit costs of powers,
integer roots, comparisons, and final parameter construction are separate
obligations.

### Integer rounding is essential

For u=2, v=3, N=33, t=2, the relaxed inequality holds:

\[
33^2=1089\le 2^{11}=2048.
\]

But the exact capacity is only

\[
Q(2)=2^4\left\lfloor\sqrt{2^3}\right\rfloor=32.
\]

The constructor therefore returns t=3, r=5, B=3. Its minimality theorem
proves that no smaller budget can work in this model.

### Executable checks

The [test source](Research/CompressionSearchTests.lean) passed 4,112 grid
cases: u,v in 1..4 and N in 0..256. An independent linear scan checks the
binary-search minimum. Further checks validate feasibility, the two root
rounding inequalities, predecessor failure, positivity, and the recorded
query bound.

The two additional examples were:

| Input parameters | Budget | Family | Baby | Queries |
|---|---:|---:|---:|---:|
| u=2, v=3, N=33 | 3 | 5 | 3 | 5 |
| u=3, v=2, N=10^18+7 | 7,201 | 372 | 7,201 | 60 |

These executions construct cost-model parameters. They do not compute the
factors of the input integers. The universal proofs establish the general
claim; the finite tests independently check the executable implementation.

## Boundary: every fixed positive power is above L[1/3]

[CompressionLBarrier.lean](Research/CompressionLBarrier.lean) proves

\[
\forall a>0,\ \forall c\in\mathbb R,\qquad
\frac{N^a}{L_N[1/3,c]}\longrightarrow+\infty.
\]

The logarithmic comparison explains the result:

\[
\frac{\log(N^a/L_N[1/3,c])}{\log N}
=a-c\left(\frac{\log\log N}{\log N}\right)^{2/3}
\longrightarrow a>0.
\]

The development proves the requisite limits, then transports them to the
repository's exact L expression on natural inputs.

The earlier compression frontier is

\[
e(\theta)=\frac{\theta}{4\theta+1}.
\]

It is positive for every fixed theta>0. Therefore the fixed frontier rate
N^{e(theta)} is not O(L_N[1/3,c]) for any fixed c. The exact sixth-root budget
has the same obstruction. Reducing a fixed positive exponent or multiplying
the budget by a smaller positive constant does not cross that asymptotic
boundary.

The theorem's scope matters. An upper bound T(N)=O(N^a) does not imply a
lower bound T(N)>=N^a. A much faster implementation can have a loose
polynomial upper bound. The theorem applying this obstruction to an actual
cost function explicitly requires an eventual lower bound. The
model-specific version requires both feasibility and the assumption that
actual charged cost is at least the budget.

Thus the development proves a separation of specified rates and model
costs. It does not prove a global factoring lower bound or the negation of
Better.MainConjecture.

The earlier sharp sum result remains valid: its coefficient is

\[
\frac{9}{144^{1/6}}\approx3.931112,
\]

rather than the balanced coefficient 4, a 1.722% reduction in that normalized
model. Its exact family has N=144k^6 and charged costs (2k,3k,2k,2k), totaling
9k. The common-cap minimum, sharp real-sum coefficient, and exact integer-sum
optimum are different optimization problems. Exact global integer-sum
optimality between family points remains open.

## Reference constants: distinguish the numerical targets

[BetterReference.lean](Research/BetterReference.lean) defines

\[
m=\frac{92+26\sqrt{13}}{27}
\]

and proves 0<m<64/9. Its named MNFS reference target uses c^3<m with the
existing deterministic machine contract.

The [Fan Factories paper, November 5, 2026](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf)
records the heuristic single-input GNFS and MNFS constants as approximately
1.9230 and 1.9019. Its factory comparisons separately account for reusable
precomputation. These reference constants originate in heuristic analyses;
the definitions here do not import those analyses as proof assumptions.

The exact rational witness c=191/100 passes the conventional coefficient
condition and fails the MNFS condition. This separates numerical inequalities.
It supplies no machine with that running time and does not separate the truth
values of the corresponding machine-existence propositions.

The current literature also contains different guarantee classes. For
example, the [official Cogentic integer-factorization README](https://github.com/google-research/google-research/blob/master/cogentic_research_papers/integer_factorization/README.md)
states an unconditional Las Vegas expected-time result L[1/3,105] and
describes a companion Lean release as forthcoming. This publication does
not independently audit that external claim. A comparison must retain its
randomness, expectation, input/output, and machine-model qualifications.

## Direct polynomial transport and preserved foundations

[PolynomialLGeneral.lean](Research/PolynomialLGeneral.lean) proves directly
that the same correct polynomial-time machine satisfies every literal
real-L bound with 0<alpha<=1 and c>0.

The proof bounds fixed polynomials by stretched exponentials and uses the
canonical binary encoding to relate input length to log N. The rate
assertion is eventual; all-input correctness is preserved from the original
machine specification. The same machine and successful executions are
retained.

This conclusion already follows on the latest main baseline by composing
its exponent-zero theorem and rate hierarchy. The new file supplies an
independent direct argument. Its smaller-exponent corollary selects
alpha=1/4 and c=1; it does not construct the assumed polynomial-time machine.

The reconciled [better.lean](better.lean) preserves all 33 existing central
theorems and adds six interface declarations. Main's proved discrete/real
bridges, exact worst-case foundations, exponent-zero/polynomial equivalence,
and explicit-output sublinear obstruction are retained. Their earlier
premise removals are not counted as new work here.

## Verification and reproduction

The project pins Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.

| Check | Observed status |
|---|---|
| Earlier four proof modules, 45 theorems | Compilation and axiom checks passed |
| Earlier combined entrypoints and 69-theorem audit | Passed |
| Earlier 4,112 grid cases and 2 special examples | Passed |
| Historical eight source-file hashes | Recovered byte-for-byte |
| Current-main preservation and 140 dependency source/object hash checks | Passed before environment loss |
| Current-main six-source compilation | First module timed out; no successful fresh module recorded |
| Current 84-theorem audit and test replay | Not reached |
| 600-second retry | Interrupted session unavailable; no completed outcome claimed |

Only propext, Classical.choice and Quot.sound appeared in the completed
earlier theorem audits. Warnings were treated as errors. Existing Mathlib
and project dependency objects were reused with explicit provenance; these
results do not mean that every dependency was freshly rebuilt.

The draft's current Lean baseline is a6310a8fe277b5dcc1a380051e53ce059b8fbc4e.
The publication parent a042b28fcd2ce8420fd0fdf7667360137bb15dca adds only
non-Lean changes, which are preserved. The historical verified checkpoint
uses its separately stated ddc71fcd... base.

For the complete current project, the pending review commands are:

~~~sh
lake exe cache get
lake build Master
lake env lean -DwarningAsError=true Research/BetterAudit.lean
lake env lean -DwarningAsError=true --run Research/CompressionSearchTests.lean
~~~

Run these from the complete repository's lean/ directory. The current
audit source enumerates 84 declarations. Its presence is not evidence that
the unfinished replay passed.

## Paths forward

1. Complete the combined current-main replay in a functioning environment.
2. Prove full bit costs for capacity evaluation, powers, roots, and the
   search controller while preserving the existing correctness/minimality
   specification.
3. Specify weighted total costs and prove an exact integer-sum optimum or
   a certified approximation gap, including rounding.
4. Refine model charges to explicit computation semantics. Keep actual
   lower bounds separate from upper envelopes when applying the obstruction.
5. Use independent bounded checks around exact powers, root transitions,
   zero cases, and rational rescalings to challenge proposed definitions.

A factoring improvement still requires a concrete correct machine and a
fully charged trace bound against a named reference. The results here
provide an exact parameter construction and a precise boundary for the
current fixed-power model.
