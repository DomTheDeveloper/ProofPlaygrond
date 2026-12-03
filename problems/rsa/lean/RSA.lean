import RSA.Restoration
import RSA.MiddleBits
import RSA.PrefixScores
import RSA.Sawtooth
import RSA.ProductHulls
import RSA.Pascal
import RSA.Carries
import RSA.Questions
import RSA.FiniteEvidence
import RSA.ToothGeometry
import RSA.ToothMidpoint
import RSA.ToothIdentities
import RSA.ToothCatalogue
import RSA.ToothCertificate
import RSA.ToothPrefix
import RSA.ToothLayers
import RSA.ToothCounts
import RSA.ToothModels
import RSA.ToothCases
import RSA.ClassNumberMoments
import RSA.ClassNumberCertificates
import RSA.CutoffArithmetic
import RSA.CutoffEvaluator
import RSA.HurwitzPrefixRank
import RSA.ImplicitRank
import RSA.FixedCutoffReach
import RSA.Isolation1000
import RSA.MidpointInformation
import RSA.WindowGeometry
import RSA.CoverageCore
import RSA.CongruenceOfSquares

import RSA.SubgroupSumBarrier
import RSA.GeneralizedFramework
import RSA.FunctionMap
import RSA.FunctionMapResidues
import RSA.BoundedRecovery

/-!
# Main bounded-recovery guarantees

By Dom the Developer.

`import RSA` includes every bounded-recovery proof and the four summary
theorems below. The two reference recoverers accept only N. The parameters
p, q, and n describe the same-width odd-prime correctness promise.

The speed comparison concerns exact square-test counts. Arithmetic cost
envelopes use the explicitly declared model in `BoundedRecovery.Costs`;
neither those envelopes nor the historical timing records prove universal
wall-clock superiority. The separated-ratio bound records a limit of the
actual first-answer square-test count, with a fixed ratio parameter.
-/

namespace RSA

open BoundedRecovery

/-- Both finite N-only reference procedures return the exact ordered prime pair. -/
theorem bounded_recovery_exact (N n p q : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p % 2 = 1) (qodd : q % 2 = 1)
    (order : q ≤ p) (product : N = p * q)
    (plo : 2^(n-1) ≤ p) (phi : p < 2^n)
    (qlo : 2^(n-1) ≤ q) (qhi : q < 2^n) :
    Affine.recoverFromProduct N = some ((p : Int), (q : Int)) ∧
      PrimeWheel.recoverFromProduct N = some (p, q) := by
  exact ⟨Affine.product_only_exact_recovery N n p q hp hq qodd order
      plo phi qlo qhi product.symm,
    PrimeWheel.product_only_exact_recovery N n p q hp hq podd qodd
      order product plo phi qlo qhi⟩

/-- The wheel uses no more square tests than parity filtering, through the
common first answer or the complete interval when neither scan succeeds. -/
theorem bounded_recovery_square_test_bound (N s W : Nat)
    (odd : (N : Int) % 2 = 1) :
    wheelSquareTests N s W ≤ paritySquareTests N s W := by
  exact finite_scan_square_test_domination N s W odd

/-- A fixed separated factor ratio forces exponential-in-factor-width
square-test work in the N-only wheel reference. This is a conditional
pointwise theorem, not a theorem asserting an infinite family of prime pairs. -/
theorem bounded_recovery_factor_gap_limit (N a n p q : Nat)
    (apos : 0 < a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p % 2 = 1) (qodd : q % 2 = 1)
    (order : q ≤ p) (product : N = p * q)
    (plo : 2^(n-1) ≤ p) (phi : p < 2^n)
    (qlo : 2^(n-1) ≤ q) (qhi : q < 2^n)
    (ratio : (a+1)*q ≤ a*p) :
    2^(n-1) < 3072*a*a*PrimeWheel.squareTestsFromProduct N := by
  exact PrimeWheel.product_only_actual_tests_dyadic_lower N a n p q
    apos hp hq podd qodd order product plo phi qlo qhi ratio

/-- The two published upper envelopes hold in the declared arithmetic model.
An ordering of upper bounds alone does not prove an ordering of runtimes. -/
theorem bounded_recovery_cost_envelopes :
    Costs.IsBigO (fun L => Costs.affineCharge L (Costs.blockSize L))
      Costs.affineEnvelope ∧
    Costs.IsBigO (fun L => Costs.boxCharge L (Costs.blockSize L) (Costs.blockWidth L))
      Costs.boxEnvelope := by
  exact ⟨Costs.affine_model_isBigO, Costs.box_model_isBigO⟩

end RSA
