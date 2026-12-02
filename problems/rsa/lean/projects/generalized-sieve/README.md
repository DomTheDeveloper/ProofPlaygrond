# Generalized finite sieves and equation families

This completed formalization provides a common interface for necessary conditions, exact exclusion certificates, shared tests, finite coverage, and predicate-call accounting. It connects the weighted equation families to the interface by proved coordinate maps.

**Verification:** Lean **4.35.0**, standard library only; **8 new modules, 129 theorems, and 178 named declarations audited**. All proofs compile without warnings. The transitive axiom audit reports only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. There are no added axioms, proof placeholders, or native-evaluation proof shortcuts. Nine terminal theorems from the existing coverage and window-geometry modules were separately replayed and audited.

[Verification record and source hashes](receipts/verification.json) · [New declaration axiom report](receipts/axioms.txt) · [Existing theorem axiom report](receipts/existing-axioms.txt) · [Source and literature mapping](SOURCES.md)

## Reproduce this result

From `problems/rsa/lean`, using the repository's pinned toolchain:

```sh
python3 projects/generalized-sieve/verify.py
```

The replay builds only `RSA.GeneralizedFramework`, `RSA.CoverageCore`, and `RSA.WindowGeometry`. It audits every new named definition, structure, and theorem, checks the declared standard-axiom allowlist, and records source hashes. It does not run a repository-wide build. The supplementary source-token scan is separate from the kernel axiom audit.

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
| [GeneralizedFramework](../../RSA/GeneralizedFramework.lean) | 4 | Integrated shared-pipeline correctness, distinct-key call bounds, and singleton correctness. |

The theorem totals exclude definitions, structures, previously existing results, and historical versions.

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

The integrated shared pipeline has the same output as the per-index pipeline, and its predicate-call bound uses the number of distinct represented keys. This proves a tighter upper bound on this explicit counter; it does not claim a measured machine-time speedup or a general factoring exponent.

For practical measurements, the remaining resources must be accounted for separately:

| Resource | Treatment here |
| --- | --- |
| `T_build` | Signature/index/certificate construction is outside the predicate counter. |
| `T_setup` | Per-instance domain construction and preparation are outside the counter. |
| `T_online` | The counter measures only supplied-predicate invocations; their internal bit costs are not represented. |
| `T_verify` | Kernel replay evidence is recorded; arithmetic certificate-generation and verification complexity are not bounded. |
| `S_index`, `S_peak` | No storage or peak-memory theorem is asserted. |

First-answer work includes construction and setup. Amortization requires an explicit reuse workload and cannot be inferred from equal discriminant signatures alone.

## Relationship to the existing formal work

The separate replay checks the existing weighted algebra, full-family coverage and recovery, and window inequalities. The full-family theorem remains a theorem about the entire specified family. It does not automatically certify a compressed or selected subfamily.

The spectral-cancellation Mathlib project contains a genuine shifted finite-ring cardinality theorem as well as conditional algebraic decoders. It is a separate dependency environment and was inspected, not freshly replayed by this project. The exact source mapping records this boundary, the floor-sum erratum, and the distinction between paper-level algorithms and the new kernel-checked results. No external paper's complexity theorem is imported as an axiom.
