# Factor-error formulas and proofs

[Paper and figures](../../../papers/factor-error/paper.md) · [Original evidence](../../../artifacts/factor-error/README.md) · [Reproduction code](../../../code/factor-error/README.md)

The formal development uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build from this directory with Elan and Lake. The optional mathlib cache reduces the first build time.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

## Claim register

| Subject | File and declaration names | Scope |
|---|---|---|
| Ratio estimate, exact signed log V, two branches, vertex and zeros | [Curve](FactorError/Curve.lean), `log_ratio`, `error_curve`, `left_line`, `right_line`, `vertex_minimum_iff`, `factor_zeros` | Positive real factors, including a repeated factor |
| Offsets, probe differences, absolute anchor, ordinary percentage sign | [Curve](FactorError/Curve.lean), `probe_difference`, `anchored_height`, `left_relative`, `higher_bit` | Model-specific comparison and inverse identities |
| Bit-length band and width limit | [Curve](FactorError/Curve.lean), `feasible_band`, `full_width_ratio` | Equal factor bit length and full product width in the numerical application |
| Harmonic estimate, uniqueness and any-list minimax lower bound | [Grid](FactorError/Grid.lean), `endpoints`, `cell_cover`, `cell_optimal`, `harmonic_unique`, `grid_covers`, `grid_sharp`, `grid_span`, `grid_formula`, `minimax` | All positive real intervals and all positive grid sizes |
| Conditional distribution, endpoints, absolute error and rounding | [Grid](FactorError/Grid.lean), `cdf_from_tail`, `cdf_derivative`, `absolute_error`, `unique_integer`. [Extensions](FactorError/Extensions.lean), `jacobian_weight`, `log_uniform_error_event`, `rounding_budget`, `rounding_threshold` | The density uses the stated continuous model. Nearest-integer uniqueness uses strict half-unit error. |
| Adaptive signs, exact search and the research question | [Direction](FactorError/Direction.lean), `bisect_correct`, `threshold_from_exact`, `EfficientDirectionIn` | Reductions proved. The existence predicate takes the chosen binary-input cost class as a parameter. |
| Weighted factor sum, empty interiors, midpoint label, half-sum roots and the general error shape | [Geometry](FactorError/Geometry.lean), `weighted_defect`, `weighted_minimum`, `weighted_discriminant`, `certificate_interior`, `midpoint_direction`, `halfsum_inverse`, `offset_arcosh`, `parabolic_bounds`, `midpoint_fraction`, `midpoint_quarter` | Exact equalities and inequalities over the stated number systems |
| Signed offsets, table costs, windows and the original two plans | [Direction](FactorError/Direction.lean), `pow_shift`, `halfsum_fingerprint`, `copy_indices`, `odd_pair_gap`. [Extensions](FactorError/Extensions.lean), `two_list_copies`, `table_cost_amgm`. [Records](FactorError/Records.lean), `signed_offset_examples` | Algebraic and modular parts and the worked offset examples |
| Prime powers and finite layout guarantees | [Profiles](FactorError/Profiles.lean), `squareCount`, `localCount`, `checked_local_images`, `two_adic_cap`, `width_65536`, `width_1048576`, `fixed_layouts`, `bit_boundaries` | Lean enumerates every unit in each odd modulus used, checks all 64 masks per portfolio, and verifies the width comparisons. `PublishedLocalFormula` records the unbounded literature statement. |
| Divisor polynomials, translation, divisibility, nonvanishing and signed bounds | [Certificate](FactorError/Certificate.lean), `eval_affine`, `eval_divisible`, `nowhere_zero`, `lower_sound`, `positive_sound`, `exclusion` | General integer certificate checker and proof of soundness |
| Exact fixed products, compositeness, and four asymmetric holes | [Cases](FactorError/Cases.lean), `control19`, `control20`, `control_gcds`, `fermat_witness`, `composite21`, `midpoint_is_floor`, `midpoint_exclusion`, `harmonic_exclusion`, `transfer19_exclusion`, `transfer20_exclusion` | Eight one-sided certificates use actual polynomial coefficients and integers. Root-free congruences use moduli 2, 7 or 11. |
| Fixed-input direct tests behind the original report | [FiniteChecks](FactorError/FiniteChecks.lean), `no_small_divisor`. [SquareWindow](FactorError/SquareWindow.lean), `first_million`, `gap_bound`. [IntegerGrid](FactorError/IntegerGrid.lean), `advance_sound`, `checked_grid`, `case21_grid_miss`. [Combined theorem](FactorError.lean), `original_case21_checks` | All integers through 2,000,000, all one million starting heights, and the actual 2,048 rounded real harmonic guesses. The grid proof propagates signed dyadic bounds through every cell. |
| Historical data, cost formula, full intervals, transferred guesses, and open #21 direction | [Records](FactorError/Records.lean), `original192`, `originalPassMillis`, `integerLo`, `transferred`, `percentError`, `odd_inclusive`, `case21DirectRecord`, `case21UnknownDirection`, `smallSideCover` | Measurements have data types. A proposition recording a possible answer does not assert it. |
| Fourier estimates, local survivor counts and order records | [Extensions](FactorError/Extensions.lean), `localFourier`, `discrepancyBound`, `paired_moment`, `survivor_lower`, `orderExponent`, `order_multiple`, `sparseObstruction`. [Records](FactorError/Records.lean), `case21MinusOrderRecord`, `case21PlusOrderRecord` | The numerical experiments and exact parameters are preserved. The unbounded Kloosterman estimate and the full Fourier inversion argument use the cited literature. Their statements are explicit and introduce no Lean axioms. |

The generic oracle has to answer every threshold on the actual semiprime. The extremal grid theorem concerns intervals of real numbers. The probability model is conditional on its sampling law. Archived model scores, large modular-product traces and timing figures are finite observations. They carry different quantifiers.

A complete [declaration index](declarations.tsv) gives source lines and separates definitions, structures, private certificates and public theorems. Independent build details are in [verification.json](verification.json).
