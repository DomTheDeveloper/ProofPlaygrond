import GeneralSieve
import SieveSelection
import ModularSieve
import SumCRT
import SumLift
import ExponentSieve
import DivisorTests
import BlockSieve
import RectangleSieve
import RectanglePolynomial
import FermatWindow
import TraceSieve
import ResidueWindow
import SumSieve
import SumSieveExample
import StageConstants
import PrimeSumBridge
import PrimeLift
import SieveComputability

/-! Kernel dependencies of the main general-sieve theorems. -/

#print axioms Antiprime.GeneralSieve.strongest
#print axioms Antiprime.GeneralSieve.exact_iff_fibers
#print axioms Antiprime.GeneralSieve.number_of_sound_rules
#print axioms Antiprime.GeneralSieve.mem_allRules
#print axioms Antiprime.GeneralSieve.all_incomplete_rules_miss_zero

#print axioms Antiprime.SieveSelection.exact_iff_cover
#print axioms Antiprime.SieveSelection.budget_preserved

#print axioms Antiprime.SieveComputability.bounded_check_primrec
#print axioms Antiprime.SieveComputability.sound_iff_nonhalting
#print axioms Antiprime.SieveComputability.sound_not_re
#print axioms Antiprime.SieveComputability.unsound_re

#print axioms Antiprime.ModularSieve.residue_first_projection
#print axioms Antiprime.ModularSieve.count_pairs
#print axioms Antiprime.ModularSieve.pair_realized_by_primes
#print axioms Antiprime.ModularSieve.sum_classes_multiply
#print axioms Antiprime.ModularSieve.lifted_sum_sieve
#print axioms Antiprime.ModularSieve.prime_allowed_sum_card
#print axioms Antiprime.ModularSieve.symmetric_sieve_factors_through_sum
#print axioms Antiprime.ModularSieve.composite_sum_collision

#print axioms Antiprime.ExponentSieve.minimum_tests
#print axioms Antiprime.ExponentSieve.all_exponent_tests

#print axioms Antiprime.RectangleSieve.succeeds_iff
#print axioms Antiprime.RectangleSieve.recover_from_evaluations
#print axioms Antiprime.RectangleSieve.exact_interval_capacity

#print axioms Antiprime.BlockSieve.recover_prime_pair

#print axioms Antiprime.FermatWindow.exact_window
#print axioms Antiprime.FermatWindow.hit_within

#print axioms Antiprime.ResidueWindow.unique
#print axioms Antiprime.ResidueWindow.recover_factor

#print axioms Antiprime.TraceSieve.trace_pow_collision
#print axioms Antiprime.TraceSieve.batch_recovery

#print axioms Antiprime.StageConstants.fixed_width_parameters

#print axioms Antiprime.SumSieveExample.sum_from_product
