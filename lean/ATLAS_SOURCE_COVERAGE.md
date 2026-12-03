# ATLAS and recurrence source coverage

Byline: Dom the Developer. Date: December 2, 2026.

## Algebraic ATLAS formalization

`Research/AtlasRecurrences.lean` covers the complete ordered assignment atlas of a component list. It retains multiplicity. Coprimality and distinctness are unnecessary for these identities.

| Source statement | Formal target | Scope |
| --- | --- | --- |
| 2^r assignments | `assignment_count` | Exact list length with multiplicities |
| Every assignment has product M | `assignment_product` | Arbitrary commutative semiring |
| Sum a^i b^j = product(u^i+u^j) | `all_mixed_moments` | All natural i,j and component lists |
| Diagonal moment = 2^r M^k | `diagonal_moment` | All natural k |
| First moment = Z_1(p+q) | `first_moment` | Supplied p,q and components |
| Second moment in s,N | `second_moment_sum_product` | Exact commutative-ring identity |
| All supplied finite polynomials aggregate | `polynomial_aggregation` | Arbitrary finite monomial list |
| First moment identifies sum | `first_moment_identifies_sum` | Integral domain and Z_1 nonzero |
| P_0=2, P_1=s, P_(k+2)=sP_(k+1)-NP_k | `powerSum_recurrence`, `powerSum_correct` | Correct when s=p+q and N=pq |
| Exactly 3n ring operations | `powerStateWithCost_spec` | Instrumented iterator; not bit complexity |
| 2^(r+1)-1 expansion-tree nodes | `enumeration_nodes_exact` | Explicit tree model, not universal lower bound |

Source: [preserved ATLAS moment notes](sources/recovered/atlas_moment_proofs.txt), sections 1–4. The grouped binomial all-score-moment formula, the complete O(rK+K²) arithmetic routine and its bit-cost analysis, monotonicity of every positive moment, optimal rational threshold degree, and quantile-compression error are not claimed to be formalized here. A later [rational threshold module](Research/AtlasRationalThreshold.lean) supplies
the lower bound and the matching construction for section 7. Its integrated
kernel audit is pending. Fresh verification of the earlier modules is recorded in `receipts/atlas-pn-verification.json`: all four modules compiled with warnings treated as errors; terminal axiom audits contain only the standard allowlisted axioms.

## Divisor-swap recurrence and literal cost

`Research/PnScaling.lean` preserves the earlier checked-core source, using explicit tactic and finite-sum imports without changing the theorem bodies. It defines the N-only divisor-swap step and proves the prime-product orbit prefix, square-root endpoint, gap recovery, and a scoped obstruction for short scalar homogeneous constant-coefficient recurrences.

For distinct primes p>q, the zero orbit begins 0,1,...,q-1,p,p+1,... and its square-root endpoint is floor(sqrt(pq))+p-q. A uniform polynomial-time N-only endpoint evaluator remains open. The source explicitly does not formalize the six-piece representation theorem.

`Research/PnCosts.lean` adds an instrumented literal iterator. Its endpoint uses exactly floor(sqrt N) transition calls, at least q on a prime product, and at least 2^k whenever q>=2^k. A transition still has its arithmetic cost. These are bounds for this iterator, not a lower bound on all endpoint evaluators or factoring methods.

This recurrence and the consecutive constant-floor spectrum are separately named source-backed structures. An initial phrase such as “0,1,2,3,...” alone does not identify a unique recurrence.

## OEIS crosswalk

The recovered corpus contains **41 distinct OEIS identifiers**: structural sequences, catalogued observables, source identities, and finite prefix certificates. They are not all new recurrence discoveries. `audit/oeis-source-index.json` supplies a status and source for each ID. These labels record source correspondence; no theorem here defines the external OEIS database and proves whole-sequence equality with it.

| Source group | OEIS identifiers | Formal connection / limit |
| --- | --- | --- |
| Sawtooth rows and prime products | A339116, A006881, A006094, A090076, A100484, A001748, A001750, A339194 | ToothGeometry/ToothCatalogue prove generic index, count, and row-sum identities; prime lookups/counts are supplied functions, so this is not a proof of each OEIS enumeration |
| Alternate rows and index conventions | A087112, A338905, A000217, A002024, A002260, A061395, A055396, A243055 | General triangular identities, model definitions, and source crosswalk; inverse examples at slots 14 and 20 remain finite |
| Neighbor/digit predicates | A007917, A078972, A085721 | Catalogued definitions and examples |
| Divisor-swap endpoint components | A020639, A032742, A046388, A198512 | Least-factor/greatest-proper-divisor and half-gap source identities; no dedicated raw-endpoint OEIS entry verified |
| Representation observables | A010060, A002487, A000120, A000045, A000032, A000108 | Thue--Morse, Stern, popcount, Fibonacci, Lucas, Catalan catalog labels; neither labels nor cost badges prove exact sequence matches or bit complexity |
| Binary runs | A005811 | Code says “A005811-ish”; exact offset/convention remains to be verified |
| Carry support and probabilities | A000045, A002487 | Carry-runs prose gives exact Fibonacci and transformed-bit Stern identities; those connections are not yet complete active Lean theorems |
| Gray/Jacobsthal/Pascal background | A003188, A001045, A007814, A065040 | Located source references; Boolean XOR and arithmetic/parity lemmas do not prove the full sequence identifications |
| Quadratic-product imaginary coefficients | A363410, A363412, A363414, A363416 | General all-prime divisibility statements for explicitly defined coefficients at d=2,3,4,5; freshly checked in the unique-root port |
| Quadratic-product real-coefficient prime lists | A363409, A363413, A363415 | Prefix certificates through 101,79,197 respectively, general finite-test equivalence, and all-index nondivisibility for prime 139; freshly checked in the unique-root port |

The catalog's `A000032` label needs additional review: its `lucas_V` code uses Q=1-style doubling formulas, so the label itself is not evidence of the intended Lucas-sequence match. No catalog implementation is silently promoted to a sequence theorem.

### Quadratic-product statements and finite certificates

The source-backed port has the unique entry point `Research.OEISQuadraticProducts`. The original files remain preserved under `archive/`; provenance and targeted verification are recorded under `audit/oeis/`. All three modules compiled on pinned Lean 4.35 with warnings treated as errors, and all 20 public theorem names passed the exact axiom audit using only `propext`, `Classical.choice`, and `Quot.sound`.

Write the product of `(1 + k sqrt(-d))`, for k=1 through n, as `A_d(n) + B_d(n) sqrt(-d)`. `triangular_factor` proves for every integer d and natural n that

`B_d(n) = n(n+1)/2 * (1 + d*z)` for some integer z.

For d≥2 and m>0, `nonzero_multiple` proves that m divides the **nonzero** term `B_d(2m)`. The four named specializations `A363410_all_primes`, `A363412_all_primes`, `A363414_all_primes`, and `A363416_all_primes` therefore quantify over every prime. They are not finite-prefix observations. The general theorem also proves the valuation identity at primes dividing d, and `evaluate_block` connects the quadratic coordinates to products in a ring with a chosen square root of −d.

For the real coefficients, `finite_test` proves that a residue scan of length 2p decides whether a prime p fails to divide **every** `A_d(n)`. `mem_primePrefix_iff` connects the bounded prime-list computation to this all-index property. The three list theorems certify only the specified bounds. Separately, `missing_prime_139` proves `139` prime and `139 ∤ A_5(n)` for **all n**. The source calls its d=5 prefix corrected because it includes 139; this makes no assertion about the current online OEIS entry.

## Additional ATLAS claims needing dedicated proofs

The supplied-parameter interval-matrix theorem gives rank=n+1-components(endpoint graph) over every field and constructs optimal ordered linear state widths with transitions in {-1,0,1}. Source: [preserved ATLAS rank notes](sources/recovered/atlas_rank_proofs.txt). The polynomial-moment module does not imply these rank results. Constructing the representation from public N and proving a uniform small width remain separate obligations.

[atlas-source-manifest.json](atlas-source-manifest.json) records source provenance, preserved source paths and SHA-256 hashes. It does not assert complete recovery of every conversation.
