import RSA

/-!
# Full bounded-recovery axiom audit

By Dom the Developer.

Every public theorem in RSA/BoundedRecovery and every main-entry summary
is audited after importing only RSA. The proof-carrying extended Euclid
implementation is audited as well. Regenerate and verify the inventory with
verify_bounded_recovery.py; permitted dependencies are propext,
Classical.choice, and Quot.sound.
-/

-- RSA.lean
#print axioms RSA.bounded_recovery_exact
#print axioms RSA.bounded_recovery_square_test_bound
#print axioms RSA.bounded_recovery_factor_gap_limit
#print axioms RSA.bounded_recovery_cost_envelopes

-- RSA/BoundedRecovery/Affine.lean
#print axioms RSA.BoundedRecovery.Affine.inverse_certificate
#print axioms RSA.BoundedRecovery.Affine.odd_coprime_power_two
#print axioms RSA.BoundedRecovery.Affine.odd_inverse_power_two
#print axioms RSA.BoundedRecovery.Affine.expanded_product_carry
#print axioms RSA.BoundedRecovery.Affine.canonical_row
#print axioms RSA.BoundedRecovery.Affine.canonical_row_unique
#print axioms RSA.BoundedRecovery.Affine.public_factor_bounds
#print axioms RSA.BoundedRecovery.Affine.smaller_public_bound
#print axioms RSA.BoundedRecovery.Affine.rows_length
#print axioms RSA.BoundedRecovery.Affine.rows_length_le_square
#print axioms RSA.BoundedRecovery.Affine.row_membership
#print axioms RSA.BoundedRecovery.Affine.odd_row_coverage
#print axioms RSA.BoundedRecovery.Affine.canonical_operand_blocks
#print axioms RSA.BoundedRecovery.Affine.candidates_length
#print axioms RSA.BoundedRecovery.Affine.verified_sound
#print axioms RSA.BoundedRecovery.Affine.candidate_reconstructs
#print axioms RSA.BoundedRecovery.Affine.power_two_even
#print axioms RSA.BoundedRecovery.Affine.candidates_complete
#print axioms RSA.BoundedRecovery.Affine.verified_complete
#print axioms RSA.BoundedRecovery.Affine.recover_sound
#print axioms RSA.BoundedRecovery.Affine.recover_complete
#print axioms RSA.BoundedRecovery.Affine.rows_length_exact_half
#print axioms RSA.BoundedRecovery.Affine.verified_length_bound
#print axioms RSA.BoundedRecovery.Affine.row_coordinates_unique
#print axioms RSA.BoundedRecovery.Affine.smaller_factor_le_sqrt
#print axioms RSA.BoundedRecovery.Affine.public_intervals_complete
#print axioms RSA.BoundedRecovery.Affine.same_width_complete

-- RSA/BoundedRecovery/AffineUniqueness.lean
#print axioms RSA.BoundedRecovery.Affine.prime_dvd_product
#print axioms RSA.BoundedRecovery.Affine.prime_pair_unique
#print axioms RSA.BoundedRecovery.Affine.prime_pair_unique_int
#print axioms RSA.BoundedRecovery.Affine.verified_ordered_by_root
#print axioms RSA.BoundedRecovery.Affine.same_width_exact_recovery
#print axioms RSA.BoundedRecovery.Affine.prime_width_at_least_two
#print axioms RSA.BoundedRecovery.Affine.product_only_exact_recovery

-- RSA/BoundedRecovery/Boxes.lean
#print axioms RSA.BoundedRecovery.Boxes.visits_eq
#print axioms RSA.BoundedRecovery.Boxes.witnesses_le_weight
#print axioms RSA.BoundedRecovery.Boxes.twice_branches_le_levels_mul_weight
#print axioms RSA.BoundedRecovery.Boxes.branches_le
#print axioms RSA.BoundedRecovery.Boxes.queries_le
#print axioms RSA.BoundedRecovery.Boxes.prefix_budget

-- RSA/BoundedRecovery/Certificates.lean
#print axioms RSA.BoundedRecovery.DifferenceSquares.sum_difference_product
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_gap_product
#print axioms RSA.BoundedRecovery.DifferenceSquares.nontrivial_factor_certificate
#print axioms RSA.BoundedRecovery.DifferenceSquares.odd_midpoint_coordinates
#print axioms RSA.BoundedRecovery.DifferenceSquares.odd_factor_midpoint_certificate
#print axioms RSA.BoundedRecovery.DifferenceSquares.midpoint_distance_identity
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_gap_increment
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_gap_step_one
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_gap_step_two
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_mod_four
#print axioms RSA.BoundedRecovery.DifferenceSquares.odd_product_parity_filter
#print axioms RSA.BoundedRecovery.DifferenceSquares.odd_ceiling_le
#print axioms RSA.BoundedRecovery.DifferenceSquares.midpoint_stop_bound
#print axioms RSA.BoundedRecovery.DifferenceSquares.square_gap_residue_witness
#print axioms RSA.BoundedRecovery.DifferenceSquares.residue_filter_excludes_square
#print axioms RSA.BoundedRecovery.AffineScan.canonical_residue_step
#print axioms RSA.BoundedRecovery.AffineScan.operand_step
#print axioms RSA.BoundedRecovery.AffineScan.product_step
#print axioms RSA.BoundedRecovery.AffineScan.difference_step
#print axioms RSA.BoundedRecovery.AffineScan.correction_step
#print axioms RSA.BoundedRecovery.AffineScan.simultaneous_step

-- RSA/BoundedRecovery/Costs.lean
#print axioms RSA.BoundedRecovery.Costs.equal_factor_width_from_product
#print axioms RSA.BoundedRecovery.Costs.public_blockSize_from_product
#print axioms RSA.BoundedRecovery.Costs.blockWidth_eq
#print axioms RSA.BoundedRecovery.Costs.blockWidth_le
#print axioms RSA.BoundedRecovery.Costs.blockSize_pos
#print axioms RSA.BoundedRecovery.Costs.factor_power_le_block_square
#print axioms RSA.BoundedRecovery.Costs.blockSize_bound
#print axioms RSA.BoundedRecovery.Costs.blockSize_square_bound
#print axioms RSA.BoundedRecovery.Costs.affine_counts_transfer
#print axioms RSA.BoundedRecovery.Costs.affine_charge_bound
#print axioms RSA.BoundedRecovery.Costs.affine_candidate_charge_bound
#print axioms RSA.BoundedRecovery.Costs.affine_input_charge_bound
#print axioms RSA.BoundedRecovery.Costs.box_prefix_linear_bound
#print axioms RSA.BoundedRecovery.Costs.box_tree_charge
#print axioms RSA.BoundedRecovery.Costs.box_forest_budget
#print axioms RSA.BoundedRecovery.Costs.box_forest_transfer
#print axioms RSA.BoundedRecovery.Costs.box_charge_bound
#print axioms RSA.BoundedRecovery.Costs.affine_model_isBigO
#print axioms RSA.BoundedRecovery.Costs.box_model_isBigO
#print axioms RSA.BoundedRecovery.Costs.wheel_charge_bound
#print axioms RSA.BoundedRecovery.Costs.upper_bounds_do_not_imply_dominance
#print axioms RSA.BoundedRecovery.Costs.recorded_largest_arithmetic

-- RSA/BoundedRecovery/Counting.lean
#print axioms RSA.BoundedRecovery.count_zero
#print axioms RSA.BoundedRecovery.count_le_length
#print axioms RSA.BoundedRecovery.count_mono
#print axioms RSA.BoundedRecovery.count_pos_of_accepted
#print axioms RSA.BoundedRecovery.count_pos_of_mem
#print axioms RSA.BoundedRecovery.count_add

-- RSA/BoundedRecovery/Gap.lean
#print axioms RSA.BoundedRecovery.Gap.ratio_gap_distance
#print axioms RSA.BoundedRecovery.Gap.separated_ratio_distance
#print axioms RSA.BoundedRecovery.Gap.distance_upper
#print axioms RSA.BoundedRecovery.Gap.separated_ratio_test_lower

-- RSA/BoundedRecovery/GapCoverage.lean
#print axioms RSA.BoundedRecovery.ceilSqrt_predecessor_square_lt
#print axioms RSA.BoundedRecovery.wheel_tests_lower_of_ratio
#print axioms RSA.BoundedRecovery.wheel_tests_dyadic_lower

-- RSA/BoundedRecovery/Periodicity.lean
#print axioms RSA.BoundedRecovery.periodic_add_mul
#print axioms RSA.BoundedRecovery.count_shift_period
#print axioms RSA.BoundedRecovery.count_shift_period_mul
#print axioms RSA.BoundedRecovery.count_full_periods
#print axioms RSA.BoundedRecovery.count_period_start_succ
#print axioms RSA.BoundedRecovery.count_period_start_independent
#print axioms RSA.BoundedRecovery.count_periodic_decomposition
#print axioms RSA.BoundedRecovery.count_periodic_residue_decomposition
#print axioms RSA.BoundedRecovery.count_periodic_weighted_identity
#print axioms RSA.BoundedRecovery.count_periodic_error_bounds
#print axioms RSA.BoundedRecovery.count_periodic_signed_error
#print axioms RSA.BoundedRecovery.count_periodic_residue_error
#print axioms RSA.BoundedRecovery.periodic_residue_hit
#print axioms RSA.BoundedRecovery.count_period_positive_of_hit
#print axioms RSA.BoundedRecovery.count_ge_full_periods
#print axioms RSA.BoundedRecovery.count_periodic_linear_bounds
#print axioms RSA.BoundedRecovery.count_periodic_128_bounds

-- RSA/BoundedRecovery/PrimeWheel.lean
#print axioms RSA.BoundedRecovery.PrimeWheel.accepted_factors
#print axioms RSA.BoundedRecovery.PrimeWheel.accepted_midpoint
#print axioms RSA.BoundedRecovery.PrimeWheel.returned_midpoint
#print axioms RSA.BoundedRecovery.PrimeWheel.scan_exact_midpoint
#print axioms RSA.BoundedRecovery.PrimeWheel.square_tests_eq_prefix
#print axioms RSA.BoundedRecovery.PrimeWheel.square_tests_eq_true_prefix
#print axioms RSA.BoundedRecovery.PrimeWheel.actual_tests_lower_of_ratio
#print axioms RSA.BoundedRecovery.PrimeWheel.actual_tests_dyadic_lower
#print axioms RSA.BoundedRecovery.PrimeWheel.public_interval_contains_midpoint
#print axioms RSA.BoundedRecovery.PrimeWheel.public_scan_exact
#print axioms RSA.BoundedRecovery.PrimeWheel.public_square_tests_eq_prefix
#print axioms RSA.BoundedRecovery.PrimeWheel.public_actual_tests_lower
#print axioms RSA.BoundedRecovery.PrimeWheel.same_width_scan_exact
#print axioms RSA.BoundedRecovery.PrimeWheel.product_only_exact_recovery
#print axioms RSA.BoundedRecovery.PrimeWheel.same_width_ratio_upper
#print axioms RSA.BoundedRecovery.PrimeWheel.product_only_actual_tests_lower
#print axioms RSA.BoundedRecovery.PrimeWheel.product_only_actual_tests_dyadic_lower

-- RSA/BoundedRecovery/Wheel.lean
#print axioms RSA.BoundedRecovery.wheelAllowed_iff
#print axioms RSA.BoundedRecovery.square_passes_wheel
#print axioms RSA.BoundedRecovery.wheel_implies_parity
#print axioms RSA.BoundedRecovery.wheel_count_le_parity
#print axioms RSA.BoundedRecovery.wheel_periodic
#print axioms RSA.BoundedRecovery.wheel_nonempty
#print axioms RSA.BoundedRecovery.equal_count_35
#print axioms RSA.BoundedRecovery.strict_count_8509
#print axioms RSA.BoundedRecovery.wheel_uniform_count_bounds
#print axioms RSA.BoundedRecovery.wheel_count_decomposition
#print axioms RSA.BoundedRecovery.wheel_count_density_error

-- RSA/BoundedRecovery/WheelCoverage.lean
#print axioms RSA.BoundedRecovery.sqrt_square
#print axioms RSA.BoundedRecovery.ceilSqrt_square_bound
#print axioms RSA.BoundedRecovery.ceilSqrt_minimal
#print axioms RSA.BoundedRecovery.midpoint_stop_complete
#print axioms RSA.BoundedRecovery.midpointAccept_iff
#print axioms RSA.BoundedRecovery.midpoint_accept_sound
#print axioms RSA.BoundedRecovery.odd_midpoint_nat
#print axioms RSA.BoundedRecovery.true_midpoint_accepted
#print axioms RSA.BoundedRecovery.true_midpoint_passes_wheel
#print axioms RSA.BoundedRecovery.true_midpoint_in_bounds
#print axioms RSA.BoundedRecovery.finite_scan_sound
#print axioms RSA.BoundedRecovery.finite_scan_complete
#print axioms RSA.BoundedRecovery.bounded_fermat_complete
#print axioms RSA.BoundedRecovery.true_midpoint_test_bounds
#print axioms RSA.BoundedRecovery.true_midpoint_count_le_parity
#print axioms RSA.BoundedRecovery.public_odd_lower_valid
#print axioms RSA.BoundedRecovery.public_fermat_complete
#print axioms RSA.BoundedRecovery.public_fermat_sound
#print axioms RSA.BoundedRecovery.accepted_passes_wheel
#print axioms RSA.BoundedRecovery.finite_scan_eq_unfiltered
#print axioms RSA.BoundedRecovery.parity_scan_eq_unfiltered
#print axioms RSA.BoundedRecovery.wheel_parity_same_answer
#print axioms RSA.BoundedRecovery.finite_scan_square_test_domination
#print axioms RSA.BoundedRecovery.finite_scan_example_35
#print axioms RSA.BoundedRecovery.finite_scan_example_8509
#print axioms RSA.BoundedRecovery.no_universal_strict_square_test_gain
#print axioms RSA.BoundedRecovery.same_width_fermat_complete

#print axioms RSA.BoundedRecovery.Affine.bezout
