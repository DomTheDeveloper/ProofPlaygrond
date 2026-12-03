# Formal source catalogue

[Generalized finite sieves and equation families: 337 public theorems in twenty modules](projects/generalized-sieve/README.md) · [Declaration axiom report](projects/generalized-sieve/receipts/axioms.txt) · [Source and paper mapping](projects/generalized-sieve/SOURCES.md)

The Std-only generalized-sieve package contains 437 public named declarations and nine private proof helpers. Its arithmetic results include:

| Module | Public theorems | Completed statement and scope |
| --- | ---: | --- |
| [QuadraticPeriods](RSA/QuadraticPeriods.lean) | 19 | `quadratic_period_iff` proves the exact divisibility criterion for global integer translations. `discriminant_least_period` proves that the raw residue period is `m/2` for positive moduli divisible by four and `m` for every other positive modulus. |
| [DiscriminantSupport](RSA/DiscriminantSupport.lean) | 17 | `accepted_bounded` and `accepted_endpoint` give the sharp bound `−(K+1) ≤ s ≤ K+1` for `K > 0`; `no_exact_boolean_period` excludes positive global periods for a Boolean test exactly representing integer squareness. |
| [SharedCoordinateInjectivity](RSA/SharedCoordinateInjectivity.lean) | 17 | `collision_multiplier_ge_twice_product` and `exists_collision_at_twice_product` establish the sharp positive threshold `M ≥ 2pq` for positive coprime natural `p,q`. `coordinate_fibre_at_most_two` counts distinct rows in one fixed-product, fixed-coordinate fibre. |
| [GeneralizedFramework](RSA/GeneralizedFramework.lean) | 9 | `exact_discriminant_not_periodic` connects exact squareness at positive `multiplier * N` to failure of the global period premise in `PeriodicAggregate`. The module also retains the completed sharing, recovery, and declared-cost results. |

Raw residue values, square-residue acceptance, and exact integer squareness have different period properties. These results give no scan-union savings, runtime bound, or factoring speedup. [Assumptions and arithmetic details](projects/generalized-sieve/README.md#13-arithmetic-restrictions-on-coordinate-and-period-reuse)

## Modular square-residue package

The separate [quadratic-residue guide](projects/quadratic-residue-structure/README.md) covers **220 public theorems, 273 public declarations, and fifteen private helpers in twenty-three Mathlib modules**. Its exact Lean and Mathlib pins are independent of the shared Std-only library. The [completed replay](projects/quadratic-residue-structure/receipts/verification.json) records the current source hashes and public-declaration axiom audit.

| Module | Public theorems | Completed statement and scope |
| --- | ---: | --- |
| [PrimeField](projects/quadratic-residue-structure/PrimeField.lean) | 12 | For finite fields of odd characteristic and nonzero `K`, the accepted count is `(card F + χ(K))/2`, including zero discriminants as squares. `card_accepted_pos_lt` gives a nonempty proper set; `acceptedResidues_zero` handles the full set at zero. |
| [TranslationStabilizer](projects/quadratic-residue-structure/TranslationStabilizer.lean) | 11 | For prime modulus, nonzero translation invariance forces constancy. A nonempty proper set has only the zero residue period; natural and integer periods are prime multiples. These abstract translation statements include the prime two. |
| [CRTCount](projects/quadratic-residue-structure/CRTCount.lean) | 17 | CRT cardinalities multiply. Translation behavior decomposes when both component sets are nonempty. `crt_enumeration_length` and `crt_nodup_enumeration_length` concern complete explicit lists only. |
| [SquarefreePeriod](projects/quadratic-residue-structure/SquarefreePeriod.lean) | 6 | `squarefree_unit_period` proves exact zero residue stabilizer for every odd squarefree modulus and unit parameter. Its natural, integer, and least-positive versions characterize periods as multiples of the modulus. The modulus one is included. |
| [OracleCount](projects/quadratic-residue-structure/OracleCount.lean) | 4 | `exact_count_queries_all` and `exact_count_query_lower_bound` prove that a finite deterministic adaptive tree, exact for every arbitrary Boolean predicate, queries every coordinate on every input. Repeated queries count separately. The arbitrary-predicate hypothesis excludes a direct lower-bound claim for structured quadratic families. |
| [IntervalCounts](projects/quadratic-residue-structure/IntervalCounts.lean) | 19 | `prefixCount_div_mod` retains the residual prefix term; `intervalCount_eq_sub` counts `[a,b)` for `a ≤ b`. `prefixCount_bounds` and `prefixCount_bounds_attained` give optimal count-only bounds for `r ≤ m`. Counterexamples rule out determining fixed prefix/interval counts from the period total alone. |
| [IncompleteSums](projects/quadratic-residue-structure/IncompleteSums.lean) | 8 | `indexed_acceptance_balance` proves `2A = card I + S + Z`, where `S` is the incomplete quadratic-character sum and `Z` the zero-discriminant correction. Index multiplicity is preserved. `same_prime_total_different_prefix` and `no_prefix_count_from_total` establish the information gap within the actual modulo-seven quadratic family. |
| [DivisorBoundary](projects/quadratic-residue-structure/DivisorBoundary.lean) | 9 | Exact neighboring-floor-sum divisor count; distinct-prime prefix threshold below the square root. |
| [CharacterApproximation](projects/quadratic-residue-structure/CharacterApproximation.lean) | 26 | Certified rational bounds and sharp precision; common-bias cancellation and endpoint-information preservation. |
| [CertifiedDivisorDecision](projects/quadratic-residue-structure/CertifiedDivisorDecision.lean) | 4 | Certified paired floor-sum estimates decide actual divisor presence and the smaller-prime threshold. |
| [IntervalDecisionCost](projects/quadratic-residue-structure/IntervalDecisionCost.lean) | 13 | Logarithmic-depth mathematical witness trace, explicit total supplied work, and necessary-filter ambiguity. |
| [QuotientPlateaus](projects/quadratic-residue-structure/QuotientPlateaus.lean) | 6 | Both neighboring quotient maps are injective below the square-root cutoff; literal equal-value grouping has one group per denominator. |
| [HarmonicBoundary](projects/quadratic-residue-structure/HarmonicBoundary.lean) | 9 | Exact harmonic residual and universal failure of the specified main-term surrogate from cutoff seven. |
| [AffineBlockCertificate](projects/quadratic-residue-structure/AffineBlockCertificate.lean) | 10 | Finite curvature and endpoint conditions imply progression exclusions and exact paired quotients. |
| [AffineBlockSize](projects/quadratic-residue-structure/AffineBlockSize.lean) | 6 | Necessary full and clipped block-size bounds, with a constructed family attaining the cutoff order. |
| [ImplicitAffineFamily](projects/quadratic-residue-structure/ImplicitAffineFamily.lean) | 7 | Two endpoint certificates imply every intermediate row, represented exclusion, and paired quotient. |
| [ImplicitFamilyRigidity](projects/quadratic-residue-structure/ImplicitFamilyRigidity.lean) | 6 | Strict common phase strip, nonflat row bound, and adjacent-family collapse to one ordinary block. |
| [ImplicitCoverageCount](projects/quadratic-residue-structure/ImplicitCoverageCount.lean) | 3 | Exact gcd-normalized distinct image size and clipped count via two pair-count expressions. |
| [ImplicitGroupWidth](projects/quadratic-residue-structure/ImplicitGroupWidth.lean) | 11 | Distinct certified points sharing N,h,B have cardinality squared below 16*t at a square-root cutoff, including clipped families. |
| [VaryingAffineFamily](projects/quadratic-residue-structure/VaryingAffineFamily.lean) | 9 | Finite quartic Bernstein controls and endpoint certificates imply all varying-step rows, exclusions and paired quotients; fixed variation and shared-support examples. |
| [BilinearRectangle](projects/quadratic-residue-structure/BilinearRectangle.lean) | 15 | Bilinear product-image identities and unscaled block aggregation over every commutative ring, with index multiplicity, degree, prime-support and unit statements. |
| [BilinearBudget](projects/quadratic-residue-structure/BilinearBudget.lean) | 7 | Positive arbitrary-aspect rectangles admit a block size whose polynomial-factor, evaluation and tail counts have combined square below 16 times rectangle area. |
| [QuadraticResidueStructure](projects/quadratic-residue-structure/QuadraticResidueStructure.lean) | 2 | `residueSquareSet_prime_eq` identifies the two set definitions. `two_prime_square_count` proves `4 * card A = (p + χ(Kp)) * (q + χ(Kq))` for coprime odd primes and nonzero component parameters. |

The modular count/period [501-case bounded receipt](projects/quadratic-residue-structure/receipts/bounded-checks.json) includes 1,954,285 complete Boolean coordinate comparisons. The squarefree nonunit formula `m/gcd(K,m)` remains a finite observed pattern in this package. Modulo nine, the unit parameter two has period three, so the squarefree hypothesis cannot be omitted. Full period does not impose a full-period storage requirement on every evaluator or establish factoring hardness.

The exact periodic identity is `P(n) = (n/m) * C + P(n % m)`, with `C = P(m)`. For a residual length `r ≤ m`, the sharp bounds are `max(0, r - (m-C)) ≤ P(r) ≤ min(r,C)`; the Lean lower bound uses natural subtraction. The structured character balance applies to any finite field and supplied finite index set, including repeated residue coordinates. Only the complete-field simplification `S = -1` requires odd characteristic and nonzero `K`. Modulo seven, `K = 1` and `K = 2` both have complete count four, while their counts on `[0,3)` are two and one. These identities supply no efficient evaluator for the remaining boundary term or incomplete character sum. The oracle theorem concerns a different, universally quantified arbitrary-predicate model and yields no factoring or general arithmetic time lower bound.

The [separate external audits](projects/generalized-sieve/SOURCES.md#completed-explicit-rate-audit) contain **29 theorems and 42 public declarations**: `ExternalRateAudit` retains its 20 theorems and 33 declarations; [ExternalThresholdGrowth](projects/generalized-sieve/ExternalThresholdGrowth.lean) adds nine theorems and nine declarations. For `k ≥ 1`, `lengthThreshold_ge_nested_power` proves `48^(40 * 16^(24^(322784*k))) ≤ lengthThreshold k`. This lower bound concerns that particular sufficient binary-input-length cutoff only. It does not show a necessary threshold, a lower bound on actual running time, or the failure of sharper bounds below the cutoff. `explicit_threshold_cases` preserves the finite-prefix fallback there. [Independent growth replay](projects/generalized-sieve/receipts/external-growth-verification.json). Both external inventories are excluded from the package totals above.

## Recurrences and modular orbit certificates

[Exact recurrences, modular dynamics, and signature bounds](projects/reverse-multiplication-certificates/)
adds 73 public theorems with a complete 130-constant axiom audit.
[Current directory-wide coverage](receipts/2026-12-02-audit/REPORT.md)
separates successful source/profile checks from remaining verification gaps.

## PN recovery

[Project and mathematical overview](projects/pn-recovery/) ·
[Claim-by-claim theorem map](projects/pn-recovery/CLAIMS.md) ·
[Declaration locations](projects/pn-recovery/declarations.tsv) ·
[Integrated verification](projects/pn-recovery/receipts/verification.json) ·
[Full axiom audit](projects/pn-recovery/receipts/axioms.txt).

This standalone Lean 4.35.0 / Mathlib project covers actual PN endpoints and
cycles, interval representations and composition, bounded residue certificates,
exact floor sums and binary strip search, affine lattice geometry, enclosure
certificates, safe tangent-width bounds, and the full concrete 63/40 parallel-width theorem. Its open propositions are separate
from its checked theorems; it asserts no general polynomial-time factorizer.

**[The Full-Period Barrier](../main/full-period-barrier/lean/FullPeriodBarrier.lean)** · [Paper](../main/full-period-barrier/paper.pdf) · [Kernel audit](../main/full-period-barrier/verification/lean-audit.txt) · [Verification record](../main/full-period-barrier/verification/verification.json). Standalone Lean 4.19.0 / Std proofs of polynomial and correction period obstructions, collision accounting, aggregate parity, and the exact aggregate periods.

[Harvey–Hittmeir full-family coverage in Lean](RSA/CoverageCore.lean) · [Kernel axiom report](receipts/coverage-core.txt)

[The balanced half-sum bound, weighted coordinates and residues modulo eight](RSA/WindowGeometry.lean)

[Boolean trade volume and the probability bounds for weighted prefix estimates](RSA/MidpointInformation.lean)

[Finite prime products and failure budgets for the 1,000-bit isolation tests](RSA/Isolation1000.lean)

[Opposite-side witnesses on 66- and 108-bit products, verified for every modulus through 251](RSA/FixedCutoffReach.lean)

[Signed reflection, midpoint parity and list-size bounds](RSA/ImplicitRank.lean)

[Modular prefix-rank carry and singleton proofs](RSA/HurwitzPrefixRank.lean)

[Hurwitz cutoff arithmetic](RSA/CutoffArithmetic.lean) · [Evaluator lemmas](RSA/CutoffEvaluator.lean) · [Axiom audit](HurwitzCutoffAudit.lean)

[Sawtooth regulator project, theorem register and kernel audit](projects/sawtooth-regulator/)

[Factor-error supplement and claim-by-claim formal register](projects/factor-error/README.md)

The historical collection counts below include private lemmas and repeated historical versions. A matched source has the same Lake hash as the input of an earlier build whose compiled object hash was also checked.

[Five freshly recompiled historical projects](receipts/fresh-historical-builds.json) · [Every declaration location](declarations.tsv) · [Project and source archive hashes](projects.json) · [Exact historical build fingerprints](receipts/matched-builds.json) · [Conjectures and open formalizations](QUESTIONS.md)

[Equal GCD and LCM families: theorem map, sharp thresholds and capacity supplements](../artifacts/gcd-sunflowers/README.md)

The table below preserves the original archive inventory and its historical build evidence. The [current source-by-source ledger](receipts/2026-12-02-audit/REPORT.md) also includes later files and separate projects.

| Project | Volumes | Lean files | Theorems and lemmas | Lake matches | Original verification |
| --- | --- | ---: | ---: | ---: | --- |
| [restoration](projects/restoration/) | 1 | 14 | 115 | 13 | — |
| [nested-restoration](projects/nested-restoration/) | 1 | 25 | 169 | 23 | — |
| [product-hulls](projects/product-hulls/) | 5 | 4 | 30 | 4 | [Record](receipts/product-hulls.txt) |
| [tip-collisions](projects/tip-collisions/) | 4 | 1 | 27 | 0 | [Record](receipts/tip-collisions.txt) |
| [midpoint-witness](projects/midpoint-witness/) | 4 | 1 | 24 | 0 | [Record](receipts/midpoint-witness.txt) |
| [pascal-bounds](projects/pascal-bounds/) | 6 | 10 | 109 | 0 | — |
| [pascal-erasures](projects/pascal-erasures/) | 6 | 8 | 52 | 0 | — |
| [pascal-one-bit](projects/pascal-one-bit/) | 6 | 5 | 23 | 5 | — |
| [carry-recurrence](projects/carry-recurrence/) | 7 | 8 | 70 | 8 | [Record](receipts/carry-recurrence.txt) |
| [carry-reflection](projects/carry-reflection/) | 7 | 3 | 24 | 0 | [Record](receipts/carry-reflection.txt) |
| [upper-words](projects/upper-words/) | 7 | 3 | 41 | 3 | [Record](receipts/upper-words.txt) |
| [pascal-centers](projects/pascal-centers/) | 6 | 4 | 47 | 3 | [Record](receipts/pascal-centers.txt) |
| [pascal-bridge](projects/pascal-bridge/) | 6,7 | 11 | 42 | 11 | [Record](receipts/pascal-bridge.txt) |
| [interval-residues](projects/interval-residues/) | 4,6 | 15 | 70 | 14 | [Record](receipts/interval-residues.txt) |
| [query-budgets](projects/query-budgets/) | 4,6 | 8 | 31 | 8 | — |
| [crt-agreement](projects/crt-agreement/) | 4 | 8 | 79 | 8 | [Record](receipts/crt-agreement.txt) |
| [harmonic-signs](projects/harmonic-signs/) | 4 | 3 | 283 | 0 | — |
| [harmonic-noise](projects/harmonic-noise/) | 4 | 2 | 21 | 2 | — |
| [directions](projects/directions/) | 4 | 1 | 23 | 0 | [Record](receipts/directions.txt) |
| [synthesis](projects/synthesis/) | 4,6,7 | 30 | 213 | 30 | [Record](receipts/synthesis.txt) |
| [grid-cost](projects/grid-cost/) | 4 | 7 | 57 | 0 | [Record](receipts/grid-cost.txt) |
| [step-bounds](projects/step-bounds/) | 4 | 4 | 87 | 0 | [Record](receipts/step-bounds.txt) |
| [prediction-checks](projects/prediction-checks/) | 6 | 1 | 3 | 0 | [Record](receipts/prediction-checks.txt) |
| [bit-windows](projects/bit-windows/) | 6 | 4 | 65 | 0 | — |
| [rates](projects/rates/) | 4 | 4 | 38 | 0 | [Record](receipts/rates.txt) |
| [rank-and-work](projects/rank-and-work/) | 4 | 2 | 22 | 0 | — |
| [carry-factor](projects/carry-factor/) | 6,7 | 3 | 49 | 3 | [Record](receipts/carry-factor.txt) |
| [semiprime-foundations](projects/semiprime-foundations/) | 4,6,7 | 19 | 124 | 19 | [Record](receipts/semiprime-foundations.txt) |
| [balanced-certificates](projects/balanced-certificates/) | 4 | 1 | 107 | 0 | [Record](receipts/balanced-certificates.txt) |
| [fixed-curve](projects/fixed-curve/) | 4 | 1 | 2 | 0 | — |
| [general-factor-models](projects/general-factor-models/) | 4 | 5 | 29 | 0 | — |
| [idempotents](projects/idempotents/) | 4 | 5 | 25 | 0 | [Record](receipts/idempotents.txt) |
| [order-model](projects/order-model/) | 4 | 1 | 32 | 0 | — |
| [quadratic-products](projects/quadratic-products/) | 4,6 | 2 | 28 | 0 | [Record](receipts/quadratic-products.txt) |
| [sparse-witnesses](projects/sparse-witnesses/) | 4,7 | 11 | 81 | 0 | — |
| [contraction](projects/contraction/) | 4 | 7 | 34 | 0 | [Record](receipts/contraction.txt) |
| [eisenstein-count](projects/eisenstein-count/) | 4 | 1 | 7 | 0 | [Record](receipts/eisenstein-count.txt) |
| [gcd-sunflowers](projects/gcd-sunflowers/) | 5 companion | 18 | 101 | 1 | [Record](receipts/gcd-sunflowers.txt) |
| [binary-smooth-factor](projects/binary-smooth-factor/) | 4 | 1 | 68 | 0 | — |
| [certified-trial-factor](projects/certified-trial-factor/) | 4 | 1 | 41 | 0 | — |
| [factor-midpoint-search](projects/factor-midpoint-search/) | 4 | 1 | 21 | 0 | — |
| [factor-ratio-bounds](projects/factor-ratio-bounds/) | 2,3 | 1 | 5 | 0 | — |
| [factoring-search-bounds](projects/factoring-search-bounds/) | 4 | 1 | 33 | 0 | — |
| [factorization-threshold](projects/factorization-threshold/) | 4 | 1 | 38 | 0 | — |
| [kitty-factoring](projects/kitty-factoring/) | 4 | 1 | 28 | 0 | — |
| [matsui-statement](projects/matsui-statement/) | 1 | 1 | 0 | 1 | — |
| [twenty-witness](projects/twenty-witness/) | 5 companion | 1 | 3 | 0 | — |
| [threshold](projects/threshold/) | 4 | 1 | 38 | 0 | — |

## Source-level trust audit

The finite checks using native evaluation and any explicit proof placeholders or axiom declarations are listed below. The scan excludes comments and quoted strings. The shared edition additionally has the kernel-generated axiom report.

| Feature | Location |
| --- | --- |
| native_decide | [projects/prediction-checks/ExactCountBit.lean, line 19](projects/prediction-checks/ExactCountBit.lean#L19) |

[Tooth geometry, square-form and midpoint declarations](TOOTH-FORMULAS.md) · [Arithmetic and axiom audit](ToothAudit.lean).

## Function maps and residue crossings

- [Prime-Pair Function Map](RSA/FunctionMap.lean) · [Paper](../papers/pq-function-map/) — Fixed-polynomial classification and rounded-norm recovery when N and an additional observation are supplied; no fast N-only evaluator is claimed.

- [Sawtooth Search V: A Map of 100 Functions of p and q](RSA/FunctionMapResidues.lean) · [Paper](../papers/sawtooth-search-v/) — A finite 100-row reconstruction map, local sum and gap residues, and explicit inverse inputs. The residue identities do not recover unknown factors.

- [Residue Crossings and the Factor Sum](projects/residue-crossings/) · [Paper](../papers/residue-crossings/) — The formal companion records 60 theorems and 70 audited declarations covering characters, CRT, two-squares criteria, and fixed-residue ambiguity.

[Residue-crossing declaration map](projects/residue-crossings/THEOREMS.tsv).
