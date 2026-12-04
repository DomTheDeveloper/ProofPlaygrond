import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! Integer certificates for rational interval menus. -/
namespace Antiprime.RankRecovery

/-- A one-sided error in a rational ratio is a certified error in the center.
All arithmetic is integral, including both the division and square root. -/
theorem ratio_center_interval {p q a b e : ℕ} (hb : 0 < b)
    (lo : b*q ≤ a*p) (hi : a*p ≤ b*q + 2*b*e) :
    q ≤ (a*(p*q)/b).sqrt ∧ (a*(p*q)/b).sqrt ≤ q+e := by
  constructor
  · apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hb).2
    calc
      q*q*b = (b*q)*q := by ring
      _ ≤ (a*p)*q := Nat.mul_le_mul_right _ lo
      _ = a*(p*q) := by ring
  · have h : a*(p*q)/b < (q+e+1)*(q+e+1) := by
      apply (Nat.div_lt_iff_lt_mul hb).2
      calc
        a*(p*q) = (a*p)*q := by ring
        _ ≤ (b*q+2*b*e)*q := Nat.mul_le_mul_right _ hi
        _ < (b*q+2*b*e)*q + b*((e+1)^2+2*q) := by
          have sq : 0 < (e+1)^2 := Nat.pow_pos (by omega)
          have pos : 0 < b*((e+1)^2+2*q) := Nat.mul_pos hb (by omega)
          omega
        _ = (q+e+1)*(q+e+1)*b := by ring
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h)

/-- Read the next menu rank directly from an integer position within a
menu. The prefix sum is the start, and the selected width gives its end. -/
def locateRank : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | r :: rs, t => if t < r then some 0 else (locateRank rs (t-r)).map Nat.succ

theorem locateRank_spec (rs : List ℕ) (t : ℕ) (ht : t < rs.sum) :
    ∃ pre r tail, rs = pre ++ r :: tail ∧ locateRank rs t = some pre.length ∧
      pre.sum ≤ t ∧ t < pre.sum + r := by
  induction rs generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    simp only [List.sum_cons] at ht
    by_cases h : t < r
    · exact ⟨[], r, rs, rfl, by simp [locateRank,h], by simp, by simpa using h⟩
    · obtain ⟨pre,s,tail,he,hit,hl,hu⟩ := ih (t-r) (by omega)
      refine ⟨r::pre,s,tail,?_,?_,?_,?_⟩
      · simp [he]
      · simp [locateRank,h,hit]
      · simp only [List.sum_cons]; omega
      · simp only [List.sum_cons]; omega

end Antiprime.RankRecovery
