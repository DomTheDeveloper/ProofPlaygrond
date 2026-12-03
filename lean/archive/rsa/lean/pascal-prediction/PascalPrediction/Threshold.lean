import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace PascalPrediction.Threshold

/-- With Q masks per row, let H be the number of correct replies. Positive
correlation in the soft decoder requires (2H-Q²)²>dQ³. Choosing each row
from m wrong words cannot enter that guaranteed region when m²d≤Q. Natural
subtraction treats an agreement below one half as zero positive surplus. -/
theorem below_decoding_regime {Q m d H : ℕ}
    (hits : 2*H ≤ Q*(Q+m*d)) (menu : m^2*d ≤ Q) :
    (2*H-Q^2)^2 ≤ d*Q^3 := by
  have hb : 2*H ≤ Q^2+Q*(m*d) := by simpa [pow_two, Nat.mul_add] using hits
  have hs : 2*H-Q^2 ≤ Q*(m*d) := by omega
  calc
    (2*H-Q^2)^2 ≤ (Q*(m*d))^2 := by gcongr
    _ = (Q^2*d)*(m^2*d) := by ring
    _ ≤ (Q^2*d)*Q := Nat.mul_le_mul_left _ menu
    _ = d*Q^3 := by ring

def Q : ℕ := 262144
def d : ℕ := 25
def m : ℕ := 97
def maximumHits := Q*(Q+m*d)/2
def firstGuaranteed := 34695282689

theorem packing_and_counts :
    (463+18-1)/18-1=d ∧ 2^18=Q ∧ Q^2=68719476736 ∧ m^2*d=235225 ∧ m^2*d ≤ Q ∧
    maximumHits=34677587968 ∧ 517*Q^2=1024*(firstGuaranteed-1) ∧
    (2*(firstGuaranteed-1)-Q^2)^2=d*Q^3 ∧
    d*Q^3<(2*firstGuaranteed-Q^2)^2 ∧ firstGuaranteed-maximumHits=17694721 := by
  decide +kernel

theorem ninety_seven_cannot_meet_promise {H : ℕ} (h : 2*H ≤ Q*(Q+m*d)) :
    ¬ d*Q^3 < (2*H-Q^2)^2 :=
  not_lt_of_ge (below_decoding_regime h (by decide +kernel))

theorem seventeen_bit_boundary : 69^2*27 ≤ 131072 ∧ 131072 < 70^2*27 := by decide

#print axioms below_decoding_regime
#print axioms packing_and_counts
#print axioms ninety_seven_cannot_meet_promise
end PascalPrediction.Threshold
