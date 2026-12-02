import RSA.BoundedRecovery.Certificates
import RSA.BoundedRecovery.Counting
import RSA.BoundedRecovery.Periodicity
import RSA.BoundedRecovery.Wheel
import RSA.BoundedRecovery.WheelCoverage
import RSA.BoundedRecovery.Affine
import RSA.BoundedRecovery.Boxes
import RSA.BoundedRecovery.Costs
import RSA.BoundedRecovery.AffineUniqueness
import RSA.BoundedRecovery.Gap
import RSA.BoundedRecovery.GapCoverage
import RSA.BoundedRecovery.PrimeWheel

/-!
# Faster Bounded Factor Recovery — shared formalization

By Dom the Developer.

Imported by the shared `RSA.lean` entry point. This module collects finite
recovery correctness, computed modular inverses, exact operation counts,
wheel/parity comparison, periodic-filter limits, dyadic-tree query bounds,
bit-width-derived arithmetic-model envelopes, and explicit factor-gap bounds.

The executable Lean specifications are mathematical reference traversals.
The cost results establish finite work-count bounds and their consequences
under the declared shared-initialization arithmetic model. They do not
establish operational cost semantics for these Lean references or the Python
implementations. No theorem proves hardware timings or turns the exponential
search envelope into polynomial factoring. Historical timings and prior-work
attribution remain evidence in the paper, rather than Lean axioms.
-/
