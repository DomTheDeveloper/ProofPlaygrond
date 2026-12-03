import FirstSuccess
import EisensteinProbe
import HardFamily
import MomentBound
import FixedDivisor
import Pocklington
import ModPowCert
import CertifiedWitness
import WitnessResidues
import Verified4096
import FiniteBudgetLaw
import PublicBounds

/-! The paper's probability claims, their extremal cases, and axiom dependencies. -/
#print axioms Antiprime.FiniteBudgetLaw.success_probability
#print axioms Antiprimes.ActualGroups.three_quarters
#print axioms Antiprime.Cyclic.winning_right_points
#print axioms Antiprime.Sampling.exact_one_quarter_repeated
#print axioms Antiprime.Sampling.counted_family_strict
#print axioms Antiprime.PublicBounds.groupedSchedule_spec
#print axioms Antiprime.PublicBounds.public_schedule_bounds
#print axioms Antiprime.PublicBounds.public_width_bounds
#print axioms Antiprime.Headline.power_of_two_width
#print axioms Antiprime.Twin.sharp_16bit_example
#print axioms Antiprimes.Counterexample.exact_uniform_probability
#print axioms Antiprimes.Counterexample.concrete_ring_histograms

-- Budget threshold and obstructions
#print axioms Antiprime.BudgetThreshold.actual_probability_threshold
#print axioms Antiprime.MinimumBudget.probability_first_crossing
#print axioms Antiprime.Eisenstein.actual_sqrt_probe
#print axioms Antiprime.Eisenstein.actual_width_probe
#print axioms Antiprime.Eisenstein.equal_orders_iff_twins
#print axioms Antiprime.Obstruction.actual_probability_lt
#print axioms Antiprime.HardFamily.all_signs_arbitrarily_large
#print axioms Antiprime.MomentBound.rough_card_lower
#print axioms Antiprime.MomentBound.exists_pair_outside_exclusions
#print axioms Antiprime.MinimumBudget.all_rates_gap
#print axioms Antiprime.Pocklington.prime_of_witnesses
#print axioms Antiprime.FixedDivisor.six_is_largest
#print axioms Antiprime.CertifiedWitness.actual_all_signs
#print axioms Antiprime.CertifiedWitness.fixture_primes
#print axioms Antiprime.CertifiedWitness.verified_all_signs
