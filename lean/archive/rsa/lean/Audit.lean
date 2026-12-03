import RSA

#print axioms RSA.Restoration.target_blocks
#print axioms RSA.Restoration.unique_cover
#print axioms RSA.MiddleBits.selected_le_total
#print axioms RSA.MiddleBits.central_constant
#print axioms RSA.PrefixScores.inclusion_exclusion
#print axioms RSA.PrefixScores.score_dominates_designated
#print axioms RSA.PrefixScores.same_sample_gain
#print axioms RSA.PrefixScores.separate_sample_order
#print axioms RSA.Sawtooth.shared_observation
#print axioms RSA.Sawtooth.census
#print axioms RSA.Sawtooth.upper_constant
#print axioms RSA.ProductHulls.packed_rectangle
#print axioms RSA.ProductHulls.diagonal_face
#print axioms RSA.ProductHulls.distinct_positions
#print axioms RSA.Pascal.linear_coefficient
#print axioms RSA.Pascal.forced_parity
#print axioms RSA.Pascal.example_667
#print axioms RSA.Carries.column_unique
#print axioms RSA.Carries.adjacent_heights
#print axioms RSA.Carries.relation_symmetry
#print axioms RSA.FiniteEvidence.small_row_witness
#print axioms RSA.FiniteEvidence.cell_upper
#print axioms RSA.FiniteEvidence.cell_optimal
#print axioms RSA.FiniteEvidence.exact_rule_needs_constant_fibers
#print axioms RSA.FiniteEvidence.public_prime_and
#print axioms RSA.FiniteEvidence.different_heads
#print axioms RSA.FiniteEvidence.exponent_collision
#print axioms RSA.CoverageCore.basis
#print axioms RSA.CoverageCore.radius_spec
#print axioms RSA.CoverageCore.full_family_coverage
#print axioms RSA.CoverageCore.true_witness_decodes
#print axioms RSA.CoverageCore.full_family_recovery

-- One public row has a negative offset. Its third step gives 25 = 11 + 2·7.
open RSA.CoverageCore in
#guard
    let g := gamma 77 3 1
    let u := (basis 77 2 5 3 g).val.1
    let L := radius 77 3 2
    let j := rowOffset 77 3 5 1 L u
    (u.a, u.b 3 g, L, j) = (1, 2, 3, -2) ∧
      (7, 11) ∈ decode 77 u.a (u.b 3 g) (j + 3^2*3)

-- Bounded recovery is part of the shared main entry point.
#print axioms RSA.bounded_recovery_exact
#print axioms RSA.bounded_recovery_square_test_bound
#print axioms RSA.bounded_recovery_factor_gap_limit
#print axioms RSA.bounded_recovery_cost_envelopes
