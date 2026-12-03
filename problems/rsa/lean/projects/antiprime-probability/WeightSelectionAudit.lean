import MultiplierGate
import ScaleSelector
import RoundedAnchor
import Envelope
import DepthUpper

/-! Kernel dependencies for the product-only selectors and capped checkpoint bounds. -/

#print axioms Antiprime.MultiplierGate.scan_eq
#print axioms Antiprime.MultiplierGate.hit_has_allocation
#print axioms Antiprime.MultiplierGate.first_iff_allocation

#print axioms Antiprime.ScaleSelector.selected_first_iff
#print axioms Antiprime.ScaleSelector.solve_sound
#print axioms Antiprime.ScaleSelector.solve_complete
#print axioms Antiprime.ScaleSelector.lane

#print axioms Antiprime.RoundedAnchor.numerator_recovers
#print axioms Antiprime.RoundedAnchor.public_sound
#print axioms Antiprime.RoundedAnchor.public_lane

#print axioms Antiprime.WeightEnvelope.outside_of_cap
#print axioms Antiprime.WeightEnvelope.cap_two_endpoints
#print axioms Antiprime.WeightEnvelope.first_cell

#print axioms Antiprime.DepthUpper.dirichlet_capped
#print axioms Antiprime.DepthUpper.depth_upper
#print axioms Antiprime.DepthUpper.quarter_bound
