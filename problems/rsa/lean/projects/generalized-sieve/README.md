# Generalized finite sieves and equation families

**Completed bounded application:** [100 generated 20-bit products](../../../experiments/bounded-semiprimes/README.md) test the formalized modular-filter and shared-product components. The elementary plain and filtered scans recover the same 66 inputs within the same candidate budget. Fewer exact-square checks did not produce a runtime improvement in the recorded instrumented implementation. The Python experiment is independently checked, not kernel-verified Lean extraction.

This completed formalization provides a common interface for necessary conditions, exact exclusion certificates, shared tests, finite coverage, representative reconstruction, periodic aggregation, and explicit cost accounting. It connects the weighted equation families to the interface by proved coordinate maps, and now establishes exact arithmetic limits on coordinate collisions and global periodicity.

**Verification:** Lean **4.35.0**, standard library only; **20 modules, 337 public theorems, and 437 public named declarations audited**. Nine private proof helpers are inventoried separately and covered transitively by the public theorem audits. All proofs compile without warnings. The transitive axiom audit reports only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. There are no added axioms, proof placeholders, or native-evaluation proof shortcuts. Nine terminal theorems from the existing coverage and window-geometry modules were separately replayed and audited.

[Verification record and source hashes](receipts/verification.json) · [New declaration axiom report](receipts/axioms.txt) · [Existing theorem axiom report](receipts/existing-axioms.txt) · [Source and literature mapping](SOURCES.md)

The second extension adds **63 completed theorems**: exact removal costs for redundant tests, actual predicate-call nonincrease under stable key sharing, mixed-power evaluation normal forms, signed point-dependent floor increments, a complete closed-endpoint criterion, and observation-fibre separation rules. [Bounded independent checks](receipts/toy-checks.json) accompany the universal Lean proofs.

The third extension adds **91 public theorems** across five additional modules and the integrated entry point: exact representative reconstruction, a concrete periodic aggregate evaluator, nonuniform filter charges, weighted compression guarantees, and exact first-answer/reuse comparisons. Five private supporting theorems complete these proofs. [Additional bounded checks](receipts/compression-checks.json) exercise the semantic and cost distinctions.

The fourth extension adds **54 public theorems**: 19 in `QuadraticPeriods`, 17 in `DiscriminantSupport`, 17 in `SharedCoordinateInjectivity`, and the terminal `GeneralizedFramework.exact_discriminant_not_periodic`. They classify every positive modulus's least raw discriminant-residue period, prove the sharp support endpoint for exact integer squareness, and establish the sharp positive shared-coordinate collision threshold. Four additional private helpers bring the package total to nine. These arithmetic results do not establish a factoring speedup.

## Reproduce this result

From `problems/rsa/lean`, using the repository's pinned toolchain:

```sh
python3 projects/generalized-sieve/verify.py
```

The replay builds only `RSA.GeneralizedFramework`, `RSA.CoverageCore`, and `RSA.WindowGeometry`. It audits every public named definition, structure, inductive type, and theorem, checks the standard-axiom allowlist, and records source hashes. Nine private proof helpers are inventoried separately and covered transitively by the public theorem audits. It also runs all three bounded Python check suites. It does not run a repository-wide build. The supplementary source-token scan is separate from the kernel axiom audit.

For the new library alone:

```sh
lake --wfail build RSA.GeneralizedFramework
lake env lean projects/generalized-sieve/Audit.lean
```

## Modules and completed results

| Module | Theorems | Principal result |
| --- | ---: | --- |
| [GeneralizedSieve](../../RSA/GeneralizedSieve.lean) | 33 | Solution preservation, exact list composition, domain completeness, separation, covered branches, and nonvacuous singleton correctness. |
| [EquationFamilies](../../RSA/EquationFamilies.lean) | 25 | Shared discriminants, distinct coordinate maps, polarization, reconstruction, stationary-distance identity, and all symmetric power sums. |
| [SharedSignature](../../RSA/SharedSignature.lean) | 17 | Exact test deduplication through keys, with candidate order and multiplicity preserved. |
| [ArithmeticCertificates](../../RSA/ArithmeticCertificates.lean) | 10 | Residue and half-open block certificates transported to weighted rows, with explicit domain restrictions. |
| [FloorCrossing](../../RSA/FloorCrossing.lean) | 12 | Exact signed floor increments and finite crossing counts for arbitrary integer-valued functions, with correct endpoints. |
| [PredicateCost](../../RSA/PredicateCost.lean) | 14 | Instrumented predicate applications, exact retained lists, and finite call bounds. |
| [FiniteCoverage](../../RSA/FiniteCoverage.lean) | 14 | Exact overlap accounting, union gains, monotonicity, and diminishing marginal gains. |
| [SymmetricNormalForm](../../RSA/SymmetricNormalForm.lean) | 15 | Arbitrary swap-invariant functions, executable mixed-power normal forms, and finite symmetric-expression evaluation. |
| [VariableFloorCrossing](../../RSA/VariableFloorCrossing.lean) | 14 | Signed point-dependent increments and denominators, exact zero-total criteria, and closed-interval boundaries. |
| [RedundantFilters](../../RSA/RedundantFilters.lean) | 17 | Exact savings from redundant-test removal and actual predicate-call nonincrease under stable deduplication. |
| [ObservationFibres](../../RSA/ObservationFibres.lean) | 15 | Fibre-preserving derived observations and the exact limits of tests restricted to those observations. |
| [FiniteCompression](../../RSA/FiniteCompression.lean) | 20 | Exact fibre reconstruction, complete solution images, singleton distinctions, and representative call counts. |
| [PeriodicAggregate](../../RSA/PeriodicAggregate.lean) | 13 | Exact repeated-block representation and a cached aggregate evaluator using `min(n,d)` supplied-value calls. |
| [WeightedPredicateCost](../../RSA/WeightedPredicateCost.lean) | 28 | Candidate-dependent declared work, exact removal savings, and stable sharing with nonuniform charges. |
| [WeightedCompression](../../RSA/WeightedCompression.lean) | 10 | Exact reconstruction and declared-work nonincrease under closure or a pointwise charge bound. |
| [ReuseAccounting](../../RSA/ReuseAccounting.lean) | 18 | Complete supplied query charges, exact break-even thresholds, and sequential query-stage peak accounting. |
| [QuadraticPeriods](../../RSA/QuadraticPeriods.lean) | 19 | Exact quadratic translation criterion and complete least-positive-period classification for raw discriminant residues. |
| [DiscriminantSupport](../../RSA/DiscriminantSupport.lean) | 17 | Sharp support bound for exact integer squareness, its attained endpoint, and absence of every positive global exact period. |
| [SharedCoordinateInjectivity](../../RSA/SharedCoordinateInjectivity.lean) | 17 | Sharp positive collision threshold `M ≥ 2pq` for positive coprime natural `p,q`, and at most two distinct rows per fixed coordinate fibre. |
| [GeneralizedFramework](../../RSA/GeneralizedFramework.lean) | 9 | Integrated sharing, singleton correctness, weighted ordering and preparation criteria, and exact-discriminant nonperiodicity. |

The public theorem totals exclude definitions, structures, nine private supporting theorems, previously existing results, and historical versions. The 437 public named declarations include the package's definitions, structures, and inductive types as well as its 337 public theorems.

## 1. What a certified sieve proves

The semantic solution predicate is an explicit parameter `Good : α → Prop`. A certified filter consists of a Boolean necessary condition and a preservation proof:

```lean
structure CertifiedFilter {α : Type u} (Good : α → Prop) where
  keep : α → Bool
  preserves : ∀ x, Good x → keep x = true
```

Execution filters an explicitly supplied finite list. It is executable when the supplied Boolean test is executable. The preservation field proves that rejection is justified; it does not prove that every survivor is a solution.

The framework keeps three additional premises explicit:

| Premise | Meaning | Consequence |
| --- | --- | --- |
| `Complete Good candidates` | Every genuine solution occurs in the initial list. | Filtering retains a complete list. An empty output rules out existence. |
| `SeparatingOn f candidates` | Every initial candidate passing the test is genuine. | The output is exactly the genuine part of the initial list. |
| `∃ x, Good x` | At least one genuine solution exists. | Together with completeness, a singleton output is genuine. |

`singleton_identifies` proves conditional uniqueness without assuming existence. `singleton_correct` adds existence before concluding that the unique survivor is genuine. This prevents a vacuous preservation certificate from certifying a false-positive singleton.

Sequential filtering equals conjunction. Reordering and repeating certified tests leave the exact output list unchanged. These are list equalities, so original order and candidate multiplicity are preserved.

Local branch conditions have a different type. Each `Branch Good` certifies solutions in its own domain. `runBranches` combines the separately filtered branches; `BranchCover` must prove that every genuine solution belongs to at least one branch. Local necessary conditions are never silently treated as global ones.

## 2. Shared products identify a polynomial, with separate coordinate maps

For integers $N=pq$, define

$$
S_{a,b}=aq+bp,\qquad D_{a,b}=aq-bp,
\qquad \Delta(N,M,s)=s^2-4MN.
$$

The library proves

$$
\Delta(N,ab,S_{a,b})=D_{a,b}^{2}.
$$

If $ab=cd=M$, the two discriminant functions are equal at every **common free argument** $s$. The weighted coordinate maps need not agree. Their exact difference is recorded without division:

$$
ac\bigl(S_{a,b}-S_{c,d}\bigr)
=(a-c)\bigl(qac-Mp\bigr).
$$

When $a,c\ne0$, equality of the coordinates is equivalent to $a=c$ or $qac=Mp$. Thus the formal reuse rule is: certify a property of the shared free-coordinate family, then pull that property back through each row's own coordinate map.

`SharedSignature` generalizes this to arbitrary index, signature, and candidate types. If `key : ι → κ` and the test is `test : κ → α → Bool`, repeated keys may be removed from a conjunction with exact output preservation. Correct equality testing is an explicit `LawfulBEq` premise for the semantic deduplication theorems. The key-list length bound alone is not a runtime claim.

## 3. Exact arithmetic certificates

`SquareCoordinate N M s` states that the discriminant is an integer square. `rowFilter` transports any certified necessary condition for this property to the integer relation $N=pq$.

`SquareResidueCertificate modulus allowed` requires an explicit proof that every square residue is accepted. The residue filter is sound for any integer modulus; constructing a useful finite table would additionally require a positive modulus and a complete residue system. This library does not assume such a table is complete merely because it was supplied.

`BlockCertificate N M lo hi` certifies nonsquareness for **every** integer coordinate in the half-open interval $[lo,hi)$. `restrictBlock` and `joinBlocks` prove restriction and adjacent-block composition. `rowBlockFilter` then excludes the inverse image of that block for any row with product $M$. Different inverse images may overlap; the theorem does not assert disjointness.

The underlying `ProductRelation N` intentionally includes every integer product pair. It therefore has sign and ordering symmetries: $(1,N)$ and $(-1,-N)$ are always distinct solutions. For singleton applications, `AdmissibleProductRelation` and `admissibleRowFilter` attach an explicit problem-specific restriction, such as positive ordered nontrivial pairs. Existence and finite-domain completeness for that restricted relation remain premises of the corresponding recovery statement.

## 4. More general properties of the equation families

The equation module proves the bilinear identities

$$
S_{a,b}S_{c,d}-D_{a,b}D_{c,d}=2(ad+bc)pq,
$$

$$
S_{a,b}D_{c,d}-D_{a,b}S_{c,d}=2(bc-ad)pq.
$$

It also proves that equal sums and products determine the same unordered integer pair. Reconstruction from a discriminant supplies the integral reconstruction equations explicitly; a square-discriminant equation alone does not supply the requested coordinates for an arbitrary weighted row.

For every natural exponent, the symmetric powers

$$
P_k=p^k+q^k
$$

obey

$$
P_{k+2}=(p+q)P_{k+1}-pqP_k,
\qquad P_0=2,\quad P_1=p+q.
$$

`powerSum_eq_of_sum_product` proves that the sum and product determine every $P_k$. Its weighted specialization uses coefficients $S_{a,b}$ and $abpq$. Consequently, additional symmetric powers are algebraically dependent on the same two invariants. Whether a representation makes them cheaper to compute is a separate question.

`SymmetricNormalForm` strengthens this in two ways. First, every function unchanged by swapping its two integer inputs agrees on pairs with equal sum and product. This is a semantic theorem and supplies no algorithm for an arbitrary such function. Second, the executable recurrence `traceRecurrence S N k` computes adjacent values together and is proved equal to the power sum when the invariants are supplied. For all natural exponents, it gives the evaluation normal form

$$
p^i q^j+p^j q^i
=N^{\min(i,j)}Q(S,N,\max(i,j)-\min(i,j)),
\qquad S=p+q,\quad N=pq.
$$

The finite expression language has separately represented diagonal monomials and paired off-diagonal monomials with integer coefficients. Evaluation agrees exactly with the invariant-based evaluator for every supplied expression. This is not a canonical-syntax uniqueness theorem or an automatic representation theorem for arbitrary bivariate polynomials. In particular, the evaluator takes the sum as an input; it does not construct the unknown sum from the product.

The stationary-distance theorem clears every denominator. If $N=pq$ and $au^2=bNv^2$, then

$$
v^2qS_{a,b}-2auvq=a(vq-u)^2.
$$

It is an exact integer identity. Analytic approximation bounds, nonzero rational coordinates, and positivity must be supplied when interpreting it geometrically.

## 5. Floor crossings, with the endpoint correction built in

For arbitrary signed integers $x$, positive $D$, and $0\le E<D$, Lean proves

$$
\left\lfloor\frac{x+E}{D}\right\rfloor
-\left\lfloor\frac{x}{D}\right\rfloor
=\mathbf1_{D\le(x\bmod D)+E}.
$$

For an arbitrary finite list and arbitrary function $f:\alpha\to\mathbb Z$, the sum of these differences equals the number of threshold crossings, counted with list multiplicity. This includes polynomial functions as a specialization without restricting the degree.

The corresponding geometric interval is $(x,x+E]$. Equality at the upper threshold counts as a crossing. A multiple at the lower endpoint is excluded. `zero_gap_with_closed_interval_multiple` proves a concrete counterexample: the floor gap at $x=0,D=2,E=1$ is zero, yet the closed interval $[0,1]$ contains the multiple $0$. Therefore the block-exclusion interface requires its own nonsquareness certificate rather than accepting a zero floor gap as a closed-region certificate.

The extension `VariableFloorCrossing` permits arbitrary signed increments:

$$
\left\lfloor\frac{x+E}{D}\right\rfloor-\left\lfloor\frac{x}{D}\right\rfloor
=\left\lfloor\frac{E}{D}\right\rfloor+
\mathbf1_{D\le (x\bmod D)+(E\bmod D)},\qquad D>0.
$$

Its finite-sum theorem allows the numerator, increment, and positive denominator to vary at every listed point. For nonnegative increments of unrestricted size, a zero sum is equivalent to the absence of multiples in every listed half-open interval. Signed terms may cancel, so the zero-total exclusion theorem explicitly retains nonnegativity.

For a single nonnegative increment, `closed_interval_empty_iff` proves the complete correction:

$$
[x,x+E]\cap D\mathbb Z=\varnothing
\quad\Longleftrightarrow\quad
\left\lfloor\frac{x+E}{D}\right\rfloor-\left\lfloor\frac{x}{D}\right\rfloor=0
\quad\text{and}\quad D\nmid x.
$$

The quotient/carry decomposition is an exact identity. Evaluating the remaining finite carry count quickly is a separate algorithmic requirement.

## 6. Overlap and submodularity

For any Boolean relation between regions and candidates, let $C(A)$ count the domain occurrences covered by at least one region in selection $A$. Let $G(A,B)$ count the additional coverage from $B$, and $O(A,B)$ their overlap. The completed identities are

$$
C(A\cup B)=C(A)+G(A,B),
$$

$$
G(A,B)+O(A,B)=C(B),
$$

$$
C(A\cup B)+O(A,B)=C(A)+C(B).
$$

For $A\subseteq B$, coverage is monotone and gains diminish:

$$
C(A)\le C(B),\qquad G(B,D)\le G(A,D).
$$

The one-region specialization is the diminishing-returns form of submodularity. Repeated selected regions do not increase coverage. The finite universe is a list; `Nodup` gives the distinct-candidate interpretation, while repeated entries otherwise act as integer multiplicities. These results justify counting new coverage rather than summing regional sizes. They do not prove a selection algorithm or an approximation ratio.

## 7. What the cost result measures

`PredicateCost.pass` increments its counter at each supplied Boolean-predicate invocation. `pipeline` sends only survivors to the next pass. The proofs establish

$$
\operatorname{calls}(f,C)=|C|,
\qquad
\operatorname{calls}(F,C)\le |F|\,|C|.
$$

For two filters, the exact total is $|C|+|f(C)|$. Hence a more selective first filter uses fewer unit predicate calls in this two-pass model. A fully reduced example on $[0,1,2]$ retains $[0]$ in both orders but uses four versus five calls.

The integrated shared pipeline has the same output as the per-index pipeline, and its predicate-call bound uses the number of distinct represented keys. The extension now also proves that stable first-occurrence key deduplication cannot increase the actual instrumented call count.

More precisely, if an extra test already passes every survivor after a prefix, removing it before any suffix preserves the entire output and saves exactly the number of prefix-survivor occurrences. This includes duplicate tests and tests implied by earlier conditions. Equal keys must determine the complete predicate on the same candidate input: equal products alone do not identify distinct weighted-row pullbacks.

Retaining first occurrences matters. `keeping_last_duplicate_can_cost_more` checks a three-candidate example in Lean: the repeated pipeline uses five calls, retaining the first occurrence uses four, and retaining the last uses six. All three return the same singleton. These comparisons concern the predicate counter and do not include preparation, key comparison, or machine-time costs.

For practical measurements, the remaining resources must be accounted for separately:

| Resource | Treatment here |
| --- | --- |
| `T_build` | Charged once in the reuse ledger; no implementation construction bound is inferred. |
| `T_setup` | Explicit per-query charge; domain construction and preparation require justified entries. |
| `T_online` | Instrumented predicate calls and supplied nonnegative weights; weight validity as bit costs is separate. |
| `T_verify` | Explicit per-query charge; proof replay evidence is recorded separately from algorithmic certificate complexity. |
| `S_index`, `S_peak` | A supplied sequential query-stage model retains the index and takes the maximum query scratch; whole-process memory requires additional accounting. |

First-answer work includes construction and setup. `ReuseAccounting` now proves exact break-even thresholds for explicitly supplied reuse workloads. Equal discriminant signatures alone do not establish the required cost bounds.

## 8. Observation fibres and independent constraints

`ObservationFibres.Respects observe test` states that the test is constant on every fibre of the chosen observation. Two listed candidates with the same observation then survive together. If one is genuine and the other is false, no certified filter respecting that observation can separate them on the supplied domain.

Appending a deterministic function of an observation leaves its fibres unchanged:

$$
(O(x),g(O(x)))=(O(y),g(O(y)))\quad\Longleftrightarrow\quad O(x)=O(y).
$$

This does not prove that a derived value is computationally useless, and it is not a factoring lower bound. A test that also inspects a candidate-dependent quantity may not respect the proposed observation. The theorem gives a precise condition to check before counting a derived formula as an independent candidate constraint.

## 9. Candidate compression with exact reconstruction

`FiniteCompression` supplies an explicit representative map $c$ and tests only
the distinct labels in `representatives c domain`. It reconstructs accepted
fibres by filtering the original domain. Its semantic premises are

$$
c(c(x))=c(x)\quad(x\in D),\qquad
c(x)=c(y)\Longrightarrow t(x)=t(y).
$$

Under these premises, reconstruction equals direct filtering as a **list**,
including order and repeated occurrences:

$$
\operatorname{filter}\bigl(x\mapsto c(x)\in
  \operatorname{filter}(t,\operatorname{distinct}(c(D))),D\bigr)
=\operatorname{filter}(t,D).
$$

`compressedPass` uses the instrumented pass on representatives and proves exactly
$|\operatorname{distinct}(c(D))|$ supplied-predicate calls, at most $|D|$. It still
constructs representative labels, removes duplicates, checks membership, and
traverses the original domain to reconstruct the output. These operations are
outside that counter. The reconstructed list need not be smaller than before.

Completeness transports to the **image of solutions** without assuming that a
representative is itself a solution. Recovering `Good` on a representative
requires `GoodRespects`, a separate constancy premise on the solution predicate.
A singleton reconstructed original still needs domain completeness and solution
existence. A singleton representative identifies only one fibre.

The module proves a Boolean counterexample: map both `false` and `true` to
`false`, accept every label, and define goodness as equality to `true`. The
domain is complete, a solution exists, and the representative map is idempotent
and closed on the domain. Its one accepted label is nevertheless not good.
Reconstruction correctly returns both original candidates; no separation
hypothesis was supplied.

## 10. An exact compressed aggregate evaluator

`PeriodicAggregate` proves the full sequence representation for an arbitrary
value type, supplied positive period $d$, and proof that $f(i+d)=f(i)$ for every
natural index. For natural-valued sequences, the aggregate is

$$
\sum_{i=0}^{n-1}f(i)
=\left\lfloor\frac nd\right\rfloor\sum_{i=0}^{d-1}f(i)
+\sum_{i=0}^{(n\bmod d)-1}f(i).
$$

`compressedSum` is a concrete evaluator. For $n<d$, it samples only the needed
prefix. Otherwise, it samples one period, multiplies its sum by the quotient,
and reuses the cached prefix for the remainder. It never constructs the expanded
$n$-element sequence. `compressedSum_spec` proves equality with direct summation
and exactly $\min(n,d)$ supplied-value evaluations. `compressedCount_spec` gives
the corresponding result for Boolean predicates.

The expansion lemmas also cover empty blocks, duplicate values, and a requested
tail longer than its block; `take` truncates that tail. Aggregate correctness for
the sequence evaluator requires $d>0$. Its numerical call count is meaningful
even at $d=0$, but that does not make its output a correct general sum.

The period is supplied and proved, not inferred from samples. Finding a short
period, proving it, evaluating each supplied value, and handling growing integer
bit lengths remain separate work. No short period for the factoring-related
carry sequences is established by this generic theorem. A period as large as
the requested range gives no reduction in supplied-value calls.

## 11. Candidate-dependent declared work

`WeightedPredicateCost.WeightedFilter` pairs a certified test with a natural
charge $w_f(x)$. The instrumented evaluator adds that charge at every supplied
predicate invocation, including rejected entries. Output and unit-call counts
agree with the earlier evaluator. Its work counter satisfies

$$
W(f::F,D)=\sum_{x\in D}w_f(x)+W(F,\operatorname{filter}(f,D)).
$$

If an extra test already passes every prefix survivor $D_P$, removing it before
any suffix preserves the exact output and saves exactly

$$
\sum_{x\in D_P}w_{\mathrm{extra}}(x).
$$

Strict savings require this sum to be positive; a nonempty survivor list does
not suffice when charges may be zero. Stable first-occurrence key sharing
cannot increase the accumulated work when the key selects the entire weighted
test, including its charge function. Candidate-dependent weights need not be
constant, but remain nonnegative.

`fewer_calls_can_have_more_declared_work` is a kernel-checked counterexample to
using the unit-call count alone as an ordering objective. On three candidates,
a selective test costs 100 per call and a weaker test costs one. The selective
test first uses four calls and work 301; the cheap test first uses five calls
and work 203. Both return the same singleton.

Supplied weights are not automatically valid bit-operation or runtime bounds.
Computing a weight, preparing the input and keys, building certificates, and
reconstruction must be charged separately when they occur in an implementation.

`WeightedCompression` connects these charges to representative evaluation. If
the representative map is closed on the original domain, its distinct labels
form a subcollection of that domain. Therefore

$$
\sum_{r\in\operatorname{distinct}(c(D))}w(r)\le\sum_{x\in D}w(x)
$$

for arbitrary nonnegative weights. The weight function need not be constant on
fibres. Combined with idempotence and compatible acceptance, the terminal
theorem proves exact reconstructed output and nonincrease of both calls and
declared work. An alternative sufficient premise allows external labels when
$w(c(x))\le w(x)$ for every original input.

A kernel-checked counterexample uses domain $[1,2]$, maps both entries to an
external label $0$, and accepts everything. Giving the original entries weight
one and label zero weight 1000 preserves exact output and reduces two calls to
one, but raises declared work from 2 to 1000. Idempotence and compatible
acceptance alone do not control cost.

## 12. First-answer costs, reuse, and space

`ReuseAccounting` supplies a separate ledger. Each query has setup, online, and
verification charges; construction is charged once. For a workload of $k$
identical queries, its declared work is

$$
T(k)=T_{\mathrm{build}}
+k(T_{\mathrm{setup}}+T_{\mathrm{online}}+T_{\mathrm{verify}}).
$$

Suppose an alternative adds construction charge $H\ge0$ and saves $s\ge0$ per
query across **all three** per-query components. The proved balance is

$$
T_{\mathrm{alt}}(k)+ks=T_{\mathrm{base}}(k)+H.
$$

Consequently strict improvement is equivalent to $H<ks$, and nonincrease is
equivalent to $H\le ks$. When $s>0$, the first strictly profitable integer
workload has size $\lfloor H/s\rfloor+1$. One-query improvement requires $H<s$.
For $s=0$, the undivided comparisons remain valid; there is no improvement when
construction overhead is positive.

The checked example uses additional construction 12 and per-query charges five
versus two: first-answer costs are 5 versus 14, four-query costs tie at 20, and
five-query costs are 25 versus 22. The heterogeneous theorem replaces $ks$ by
the sum of explicitly supplied nonnegative per-query savings. It does not cover
signed mixtures of per-query gains and losses.

The declared **sequential query-stage** peak is

$$
S_{\mathrm{index}}+\max_j S_{\mathrm{temporary},j}.
$$

This models one retained index and at most one active query's temporary storage.
Construction workspace, concurrent queries, and accumulated retained outputs
are not included. Relating these ledger entries to an implementation remains a
separate obligation. Construction is still charged for an empty workload;
query scratch is not.

## 13. Arithmetic restrictions on coordinate and period reuse

### Raw quadratic residues have an exact period criterion

For integer coefficients and integer inputs, `QuadraticPeriods.quadratic_period_iff` proves

$$
\forall x\in\mathbb Z,\quad
\bigl(A(x+h)^2+B(x+h)+C\bigr)\bmod m
=\bigl(Ax^2+Bx+C\bigr)\bmod m
$$

if and only if

$$
m\mid 2Ah\qquad\text{and}\qquad m\mid Ah^2+Bh.
$$

This criterion uses Lean's integer Euclidean remainder and needs no sign assumption on $m$ or $h$. The constant term cancels from the translation difference. Changing it therefore leaves the **set of periods** unchanged, without identifying the residue functions themselves.

For the shared discriminant residue $R_{K,m}(x)=(x^2-4K)\bmod m$, the criterion becomes

$$
h\text{ is a global raw-value period}
\quad\Longleftrightarrow\quad m\mid 2h\;\text{ and }\;m\mid h^2.
$$

For every positive modulus, `discriminant_least_period` gives the complete least-positive-period classification:

$$
P(m)=
\begin{cases}
m/2,&4\mid m,\\
m,&4\nmid m.
\end{cases}
$$

The second case includes both odd moduli and $m\equiv2\pmod4$; `discriminant_twice_odd_period_iff` proves the latter case explicitly. Every positive raw-value period satisfies the cleared bound $m\le2h$. These results concern the full sequence of residue values. They do not bound the period of a Boolean test applied to those values. The formal example `raw_values_and_square_acceptance_differ` uses $K=1,m=4$: every coordinate has a square-residue witness, while the raw residue function has least positive period two.

### Exact integer squareness has bounded support and no positive global period

`DiscriminantSupport.Accepted K s` means that $s^2-4K$ is an **integer square**, with no modular reduction. For $K>0$, `accepted_bounded` proves

$$
\operatorname{Accepted}(K,s)\quad\Longrightarrow\quad |s|\le K+1.
$$

The bound is attained because $(K+1)^2-4K=(K-1)^2$. Thus $K+1$ is the largest accepted nonnegative coordinate; this does not assert acceptance of all intervening coordinates. Every positive shift sends this known endpoint to a rejected coordinate, so no positive translation preserves exact acceptance on all nonnegative integers.

The integrated theorem `GeneralizedFramework.exact_discriminant_not_periodic` connects this result to the cached evaluator. If $0<\text{multiplier}\cdot N$ and a supplied `test : Nat → Bool` satisfies

$$
\forall s\in\mathbb N,\quad
\operatorname{test}(s)=\mathrm{true}
\quad\Longleftrightarrow\quad
s^2-4(\text{multiplier}\cdot N)\text{ is an integer square},
$$

then `PeriodicAggregate.Periodic test d` is false for every $d>0$. Exact global squareness therefore cannot supply that evaluator's positive-period premise in this case. A periodic modular necessary condition is a different predicate and remains compatible with these results.

The hypotheses and range matter. At $K=0$, every coordinate is accepted. For positive $K$, the tail beyond $K+1$ is constantly false and does satisfy translation identities. The global obstruction does not rule out finite-window coincidences, eventual periodicity, or another method of evaluating finite counts. The positive-support theorems make no claim for negative $K$.

### Distinct shared-product rows first collide at twice the factor product

`SharedCoordinateInjectivity` works with natural coefficients and the coordinate $S_{a,b}=aq+bp$. For fixed positive coprime natural numbers $p,q$, two distinct rows with

$$
ab=cd=M>0,\qquad S_{a,b}=S_{c,d}
$$

must have the scaled form

$$
(a,b)=(pk,q\ell),\qquad(c,d)=(p\ell,qk),
\qquad k,\ell>0,\quad k\ne\ell.
$$

Consequently $pq\mid M$ and $M\ge2pq$. The lower bound is attained by $(p,2q)$ and $(2p,q)$, whose common coordinate is $3pq$. `coordinate_injective_below_twice_product` proves injectivity for $0<M<2pq$, and `coordinate_injective_at_product` includes the boundary $M=pq$.

Coprimality and positivity are essential to this threshold statement. In particular, equal nontrivial factors $p=q>1$ are outside its coprime hypotheses, and $M=0$ is excluded. The cast theorem relates these natural coordinates to the existing integer convention; it does not extend the threshold result to arbitrary signed coefficient rows.

Without coprimality or positive $M$, `coordinate_fibre_at_most_two` still proves a separate result for fixed positive $p,q$: at a fixed product $M$ and a fixed coordinate, there are at most two **distinct coefficient pairs**. This is not a bound on the number of rows overall or on repeated list occurrences. Neither this fibre bound nor coordinate injectivity bounds overlap of scan intervals, the size of their union, the gain from shared evaluations, or elapsed time.

## Bounded independent checks

The Python checks use small signed integers, supplied coordinate pairs, and four-element Boolean tables. They check representations independently of the Lean tactics. They are not factoring experiments or asymptotic performance evidence.

| Check | Cases passing |
| --- | ---: |
| Signed quotient-plus-carry identity | 64,233 |
| Explicit half-open and closed lattice intervals, a subset of the preceding cases | 32,643 |
| Point-dependent finite sums | 2,000 |
| Signed cocycle identities | 17,787 |
| Mixed symmetric powers | 23,409 |
| Finite symmetric expressions | 2,000 |
| Exact redundant-test removal, including duplicate candidate occurrences | 54,166 |
| Stable test deduplication | 9,362 |
| Derived-observation fibres | 720 |

Among the bounded interval cases, 1,079 had zero floor gap but a nonempty closed interval, confirming why the lower endpoint must be checked. Among the specified deduplication cases, 5,200 had strictly fewer predicate calls. These frequencies describe only the constructed finite checks. One four-candidate example reduced calls from 12 to 8 with identical output. [Full parameters and results](receipts/toy-checks.json) · [Independent checker](toy_checks.py)

The additional [compression and cost checks](receipts/compression-checks.json)
use finite label maps, supplied periodic tables, and generic weighted filters:

| Additional check | Cases passing |
| --- | ---: |
| Exact representative reconstruction | 432, covering all 41 idempotent maps on four labels and their compatible tables |
| Closed-domain representative work bounds | 1,296 checks, containing 246 distinct map/domain/weight configurations |
| Exhaustive binary periodic blocks | 6,426 |
| Seeded natural-valued periodic blocks | 3,000 |
| Stable weighted-test deduplication | 28,086 |
| Exact conditional weighted removal | 8,492 eligible cases from 12,000 seeded trials |
| Uniform reuse comparisons | 15,252 |
| First strictly profitable workload witnesses | 492 |
| Heterogeneous query arrays | 3,000 |

The 3,508 nonredundant random trials are recorded as skipped because they do not
satisfy the removal theorem's premise. Among eligible removals, 652 have zero
declared saving. These counts describe constructed finite inputs; overlapping
subcases must not be summed into a claimed number of independent inputs. The
seven-entry period example returns 429 for 1,000 positions using seven supplied
predicate calls. It is a generic periodic-table check, not a factoring result.
The outside-representative example also checks identical output with calls
decreasing from two to one while declared work rises from 2 to 1000.
The [checker](compression_checks.py) and JSON record include bounds and seeds.

The third suite checks the new arithmetic statements independently on small supplied parameters. [Arithmetic receipt](receipts/arithmetic-checks.json) · [Independent checker](arithmetic_checks.py)

| Arithmetic check | Recorded cases |
| --- | ---: |
| Quadratic translation criterion | 160,720 coefficient/modulus/shift cases, with 1,366,120 residue comparisons |
| Least raw discriminant periods | 720 modulus/constant cases, including all three modulus classes, and 29,160 positive shifts |
| Shared-coordinate row comparisons | 219,904 unordered distinct-row comparisons in 15,360 supplied coprime pair/product sets; 272 collisions |
| Exact integer-square support | 31,560 positive-`K` signed-coordinate cases; 612 accepted |
| Positive-shift support witnesses | 1,200 specified endpoint/iterate pairs |
| Zero-product boundary | 501 coordinates at `K = 0`, all accepted |

The quadratic checks use positive moduli only. The row checks supply `p,q` and restrict them to coprime values; 97 noncoprime input pairs are recorded as skipped. Their coefficient rows are positive and their products range from 1 through 120. The universal Lean fibre theorem has broader scope than this bounded check. The receipt records all remaining parameter bounds and overlapping subcase counts; these counts must not be combined into a total of independent inputs. None of these checks searches for unknown coordinates or measures factoring performance.

## Relationship to the existing formal work

The separate replay checks the existing weighted algebra, full-family coverage and recovery, and window inequalities. The full-family theorem remains a theorem about the entire specified family. It does not automatically certify a compressed or selected subfamily.

The spectral-cancellation Mathlib project contains a genuine shifted finite-ring cardinality theorem as well as conditional algebraic decoders. It is a separate dependency environment and was inspected, not freshly replayed by this project. The exact source mapping records this boundary, the floor-sum erratum, and the distinction between paper-level algorithms and the new kernel-checked results. No external paper's complexity theorem is imported as an axiom.

A [completed external proof audit](SOURCES.md#completed-external-proof-audit) separately records the pinned *Deterministic Factoring* repository. Its terminal `Solution` replay and eight-declaration axiom audit passed with only standard Lean axioms. Its strict warning gate failed on 1,349 existing deprecation or lint warnings across 89 modules; this failure is preserved in the receipts. That external theorem and dependency environment are separate from the 20 Std-only modules counted here. No external algorithm implementation was imported, and the replay establishes no practical performance or crossover claim. The completed [explicit rate audit](SOURCES.md#completed-explicit-rate-audit) additionally supplies 20 proved theorems and 13 definitions exposing effective length thresholds, finite-prefix constants, a literal source-cost majorant, and its rate conversions. These 33 declarations were independently axiom-audited; they are counted separately from the Std-only library. The separate [quadratic-residue structure project](../quadratic-residue-structure/README.md) proves exact Boolean acceptance counts and full periods for odd squarefree moduli with unit parameters.

The completed [sufficient-threshold growth audit](SOURCES.md#completed-sufficient-threshold-growth-audit) adds nine independently replayed theorems. For the particular sufficient cutoff from the rate audit it proves $L_k\ge48^{40\cdot16^{24^{322784k}}}$ for $k\ge1$, together with the finite-prefix fallback below it. This is a bound on that cutoff expression, not on necessary thresholds or actual algorithm runtime. The external rate and growth files contain 29 theorems and 42 public declarations in total, excluded from the Std-only inventory.

The [varying-family extension](../quadratic-residue-structure/VARYING_FAMILIES.md) proves finite changing-step certificates, bilinear block-product identities with multiplicity, and construction-inclusive scalar size bounds; global certificate construction and coverage remain separate obligations.

The separate modular project now contains 220 public theorems and 273 public declarations in twenty-three modules. Its [exact-decision criteria](../quadratic-residue-structure/DECISION_CRITERIA.md) connect actual divisor boundaries, certified approximation precision, and logarithmic witness-isolation traces with explicit supplied costs; an efficient arithmetic evaluator remains a separate premise. Its interval extension proves exact boundary formulas, sharp count-only bounds, and an incomplete character-sum identity with its zero correction. The actual quadratic family modulo seven shows that complete-cycle totals do not determine proper-prefix counts. Its adaptive-oracle lower bound is restricted to exact counting of all arbitrary Boolean predicates; it does not establish factoring hardness or a bound for structured arithmetic evaluators. A [primary-source interface review](SOURCES.md#source-interface-check-of-a-sharper-claimed-rate) separately records the newer claimed square-root-log rate without treating it as a theorem of this Lean project.
