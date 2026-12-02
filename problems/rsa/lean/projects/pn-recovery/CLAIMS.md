# Claim register

By Dom the Developer.

All theorem names below are relative to their displayed namespace. The integrated
[verification record](receipts/verification.json) binds the results to exact source
hashes. A proposition declared with `def ... : Prop` is a specification, not a proof
of its truth.

| Claim | Lean location and principal declaration | Scope |
| --- | --- | --- |
| The actual PN endpoint equals the square root plus the factor gap | [Endpoint](PNRecovery/Endpoint.lean), `PNRecovery.Endpoint.endpoint_eq_sqrt_add_gap` | Distinct primes `q < p`; endpoint is the actual iterate of the `N`-only map. |
| Endpoint formula for every `N ≥ 2` | [Endpoint](PNRecovery/Endpoint.lean), `endpoint_eq_least_factor_formula` | Uses the least prime factor, with natural-number subtraction. Includes prime and square inputs. |
| Endpoint determines a proper factor pair | [Endpoint](PNRecovery/Endpoint.lean), `recoverPair_endpoint_composite` | Every composite `N ≥ 2`; complementary factor need not be prime. No fast endpoint evaluator is assumed or proved. |
| Complete forward and backward dynamics | [PnCycles](PnCycles.lean), `PnScaling.iterateFrom_closed_form`, `all_states_return_iff_lcm`; [Endpoint](PNRecovery/Endpoint.lean), `orbit_backward` | Explicit formulas use supplied `p,q`. Inverse identities are on states below `N`. |
| Every power has at most six translation intervals | [SixIntervals](PNRecovery/SixIntervals.lean), `PNRecovery.SixIntervals.six_interval_cover` | Full interval coverage and constant integer displacement, not merely a breakpoint count. Partition uses supplied factors. |
| Composition uses at most nine intermediate intervals | [Composition](PNRecovery/Composition.lean), `PNRecovery.Composition.composition_nine_interval_cover` | Full translation and coverage theorem for the actual composition. |
| Canonical six-interval representation after composition | [Composition](PNRecovery/Composition.lean), `composition_canonical_six_interval_cover` | Repartition theorem for the `(k+ℓ)`th power; not verification of a particular merge implementation. |
| Short recurrence obstruction | [PnScaling](PnScaling.lean), `PnScaling.semiprime_no_short_homogeneous_recurrence` | The stated homogeneous rational recurrence and prefix model only. No general lower bound for fast iteration or factoring. |
| Exact prefix counts and CRT refinement | [Residues](PNRecovery/Residues.lean), `PNRecovery.Residues.prefix_count_eq`, `closed_interval_count`, `crt_complete` | Arbitrary canonical finite residue sets; positive moduli and the stated inverse/coprimality conditions. |
| Fixed-period survivor hull remains wide | [Residues](PNRecovery/Residues.lean), `periodic_hull_width` | Explicit nonempty survivor/extremality hypotheses; the bound concerns this hull estimator only. |
| Integer square-root half-gap brackets | [Brackets](PNRecovery/Brackets.lean), `PNRecovery.Brackets.initial_bracket` | Requires a positive lower bound on the smaller factor and the nonsquare/hyperbola hypotheses. |
| Actual bounded residue filtering never removes a true point | [BoundedEstimates](PNRecovery/BoundedEstimates.lean), `PNRecovery.BoundedEstimates.true_point_survives` | Requires `gcd(N,6)=1` and membership in the requested bracket. Necessary conditions modulo 12, 5, 7, 11, and 13; surviving the filter is not sufficient to be a factorization. |
| The three finite survivor lists and estimate radii | [BoundedEstimates](PNRecovery/BoundedEstimates.lean), `survivors_37399`, `survivors_32743`, `survivors_36391`, `unique_37399`, `certificate_32743`, `certificate_36391` | Lists are computed by the actual filter. Recovery/radius statements retain the stated smaller-factor bound; radii directly concern `sqrt N + 2t`. |
| Derive those bounds from a larger factor at most 255 | [FactorPromises](PNRecovery/FactorPromises.lean), `PNRecovery.FactorPromises.ceiling_factor_bound`, `certificate_37399_of_larger_factor_le_255`, and the corresponding 32743/36391 theorems | The hyperbola equation and the explicit upper bound on `y+t` imply the smaller-factor bounds; the bound 255 is not acquired unconditionally. |
| Connect a prime hyperbola point to the actual endpoint | [FactorPromises](PNRecovery/FactorPromises.lean), `endpoint_of_prime_hyperbola_point` | Positive `N,t`, hyperbola equation, and primality of both `y+t` and `y-t`. |
| Exact rational-column counts | [FloorSum](PNRecovery/FloorSum.lean), `PNRecovery.FloorSum.prefix_column_count` | Counts all integer ordinates between the specified rational bounds, including empty columns. |
| Executable signed Euclidean floor sums | [EuclideanFloorSum](PNRecovery/EuclideanFloorSum.lean), `PNRecovery.FloorSum.signed_euclidean_correct` | Total terminating recursion proved equal to the finite sum. `euclidean_two_step_halves` is a descent lemma, not a complete bit-cost analysis. |
| Executable binary rank extraction | [PrefixSearch](PNRecovery/PrefixSearch.lean), `PNRecovery.PrefixSearch.kthPrefix_correct` | Any supplied monotone exact prefix count, with positive requested rank and sufficient total count. |
| Floor-sum counts and binary search recover actual strip candidates | [StripSearch](PNRecovery/StripSearch.lean), `PNRecovery.StripSearch.fastPrefix_correct`, `candidateAtRank_correct`, `candidateAtRank_ne`, `grid_strip_membership` | Computes a candidate column and a ceiling ordinate. Distinct-rank output uses the proved at-most-one-point-per-column condition. Candidates still require the hyperbola equation. |
| All hyperbola points lie in one determinant-24 grid | [Grid24](PNRecovery/Grid24.lean), `PNRecovery.Grid24.common_grid` | `gcd(N,6)=1`; the common grid is selected from `N mod 24`, before choosing solutions. |
| Determinant 24 is sharp for the modular-24 affine hull | [Grid24](PNRecovery/Grid24.lean), `maximal_affine_determinant_mod24` | Every affine lattice containing all integer lifts of all mod-24 solutions has determinant dividing 24. This is not the all-moduli theorem. |
| Four-point local field obstruction | [FourPoints](PNRecovery/FourPoints.lean), `PNRecovery.FourPoints.four_points_not_on_proper_affine_line` | Field with `2 ≠ 0`, `3 ≠ 0`, `N ≠ 0`. Does not cover arbitrary prime-power rings or the CRT/index assembly. |
| Small strip area forces collinearity | [Lattice](PNRecovery/Lattice.lean), `PNRecovery.Lattice.parallel_strip_collinear` | Explicit integer determinant and strict area certificate. |
| Primitive line captures every integer point in a certified strip | [Lattice](PNRecovery/Lattice.lean), `certified_strip_line` | Two distinct strip-grid points are supplied. They need not be genuine hyperbola points. |
| At most two hyperbola points in a certified block | [Grid24](PNRecovery/Grid24.lean), `certified_block_at_most_two`; [Block](PNRecovery/Block.lean), `PNRecovery.Block.at_most_two` | Positive `N`, `gcd(N,6)=1`, and a valid block certificate. |
| Exact supporting line and rounded upper chord | [Enclosure](PNRecovery/Enclosure.lean), `PNRecovery.Enclosure.support_of_square_certificate`, `rounded_chord` | Algebraic proofs over an ordered field, using explicit square inequalities; no floating-point approximation. |
| Complete reduction of a genuine point to an integer quadratic | [Block](PNRecovery/Block.lean), `PNRecovery.Block.complete_line_reduction` | Successful certificate, common grid, and two located distinct strip-grid points. Does not assume those two points already factor `N`. |
| Executable certificate construction | [Construction](PNRecovery/Construction.lean), `PNRecovery.Construction.buildBlock`, `buildBlock_covers` | Inputs are only `N,u,h`. The builder may return `none`; successful outputs carry all required enclosure/area proofs. |
| Computed adaptive width guarantees constructor acceptance | [ConstructionGuarantee](PNRecovery/ConstructionGuarantee.lean), `PNRecovery.ConstructionGuarantee.buildBlock_some`, `buildBlock_isSome` | The original natural scale/domain/computed-width hypotheses with determinant 24 imply a successful `buildBlock` result. Area and radicand checks are proved, not assumed. |
| Safe 5/4 tangent width | [WidthBounds](PNRecovery/WidthBounds.lean), `PNRecovery.WidthBounds.rounded_tangent_safe` | Derives the area budget from scale, full-domain, square-witness, and rounding hypotheses. This tangent/chord trapezoid differs from the parallel strip used by `buildBlock`. |
| Full 63/40 parallel width, including computed square roots | [ParallelWidth](PNRecovery/ParallelWidth.lean), `PNRecovery.ParallelWidth.rounded_parallel_safe`, `adaptive_parallel_width` | Proves `Questions.AdaptiveParallelWidthStatement` from its original scale/domain/computed-width hypotheses. Derives the interpolation, support, contact, and rounding estimates internally. |
| Exact final area-budget constants | [Budget](PNRecovery/Budget.lean), `PNRecovery.Budget.parallel_budget_constant`, `tangent_budget_constant` | Rational identities/inequalities. The generic budget-combination lemmas have explicit component hypotheses. |
| Original table, sample sequences, and selected 40-bit endpoint | [EndpointCertificates](PNRecovery/EndpointCertificates.lean), `PNRecovery.Endpoint.original_table_recovery`, `endpoints_2_through_40`, `endpoint_906136522757` | Kernel-checked values; actual endpoint certificates use the endpoint theorem and proved primality where needed. |
| 98 recorded arithmetic rows | [Records](PNRecovery/Records.lean), `PNRecovery.Records.every_record_valid` | Product, factor order, square-root bracket, and gap/endpoint-formula arithmetic. Does not separately prove primality or actual iteration for all 98 rows. |

## Remaining goals

[Questions.lean](PNRecovery/Questions.lean) states the uniform exact endpoint goal,
the uniform endpoint-window goal, and the all-moduli affine-index goal as
propositions. None is assumed as an axiom. Its concrete parallel-width specification
is now proved by `ParallelWidth.adaptive_parallel_width`.

The endpoint-machine abstraction still needs concrete computable bit-machine
semantics. Neither a uniform polynomial-time endpoint program nor a uniform
`N^(1/6) poly(log N)` error window has been constructed here. The general
all-moduli index requires prime-power lifting, the powers-of-two and
powers-of-three saturation arguments, and a CRT/lattice-index bridge beyond the
checked modulus-24 and field lemmas.

The complete adaptive block schedule, global coverage, quadratic-root extraction,
and bit-operation accounting must still be assembled into one verified solver.
The project proves the stated components and exact finite certificates; it does
not formalize the full external Python experiment loop or its measured timings.
