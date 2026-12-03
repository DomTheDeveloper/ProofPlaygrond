import WeightedFermat
import WeightedGap
import DoubleMidpoint
import MultiplierCollision
import SumExponent
import SumPeriod
import AffineCover
import SparseCover
import PopulationTransfer

/-! Kernel dependencies of the public factor-cover results. -/

#print axioms Antiprime.WeightedFermat.weighted_identity
#print axioms Antiprime.WeightedFermat.exact_window
#print axioms Antiprime.WeightedFermat.step_recovers
#print axioms Antiprime.WeightedFermat.scan_sound
#print axioms Antiprime.WeightedFermat.scan_complete
#print axioms Antiprime.WeightedFermat.budget_from_gap
#print axioms Antiprime.WeightedFermat.first_point
#print axioms Antiprime.WeightedFermat.roots_of_square
#print axioms Antiprime.WeightedFermat.classify_split

#print axioms Antiprime.DoubleMidpoint.first_iff_gap
#print axioms Antiprime.DoubleMidpoint.first_recovers

#print axioms Antiprime.SumExponent.sum_power
#print axioms Antiprime.SumExponent.baby_giant_iff
#print axioms Antiprime.SumExponent.hidden_collision
#print axioms Antiprime.SumExponent.recover_unique_offset
#print axioms Antiprime.SumExponent.all_collisions_iff
#print axioms Antiprime.SumExponent.period_covers_iff
#print axioms Antiprime.SumExponent.simultaneous_unique

#print axioms Antiprime.AffineCover.decode
#print axioms Antiprime.AffineCover.menu_length
#print axioms Antiprime.AffineCover.covers
#print axioms Antiprime.AffineCover.recover_sound
#print axioms Antiprime.AffineCover.recovers_pair

#print axioms Antiprime.SparseCover.length_offsets
#print axioms Antiprime.SparseCover.cover
#print axioms Antiprime.SparseCover.public_span
#print axioms Antiprime.SparseCover.recover_sparse_multiple
#print axioms Antiprime.SparseCover.public_recovery
#print axioms Antiprime.SparseCover.public_multiple_example

#print axioms Antiprime.PopulationTransfer.discrepancy_bound
#print axioms Antiprime.PopulationTransfer.asymptotic_transfer
