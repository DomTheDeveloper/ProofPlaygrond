import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Bridge

/-- The parity of the first outgoing carry when whole integers are written in radix B. -/
def carry (p q B : ℕ) := ((p % B) * (q % B) / B) % 2

theorem quotient_split {p B : ℕ} (q : ℕ) (hp : p<B) :
    p*q/B = (p%B)*(q%B)/B + p*(q/B) := by
  have hb : 0<B := by omega
  have he : p*q = p*(q%B)+(p*(q/B))*B := by
    have h := congrArg (fun z : ℕ => p*z) (Nat.mod_add_div q B)
    calc p*q = p*(q%B + B*(q/B)) := h.symm
         _ = _ := by ring
  rw [Nat.mod_eq_of_lt hp, he, Nat.add_mul_div_right _ _ hb]

/-- One carry comparison decides which side of the cut contains q. -/
theorem cut {p q B : ℕ} (hp : p<B) (hodd : p%2=1) (hq : q<2*B) :
    ((p*q/B)%2 ≠ carry p q B) ↔ B≤q := by
  rw [quotient_split q hp]
  unfold carry
  by_cases hb : B≤q
  · have hpos : 0<B := by omega
    have hl : 1≤q/B := (Nat.le_div_iff_mul_le hpos).2 (by simpa using hb)
    have hu : q/B<2 := (Nat.div_lt_iff_lt_mul hpos).2 hq
    rw [show q/B=1 by omega,mul_one]
    omega
  · have := Nat.div_eq_of_lt (Nat.lt_of_not_ge hb)
    rw [this,mul_zero,add_zero]
    simp [hb]

/-- Public comparison for the plaintext product, parameterized by a carry-bit evaluator. -/
def locate (N : ℕ) (bit : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | k+1,l,u =>
    if l<u then
      let B := (l+u+1)/2
      if (N/B)%2 ≠ bit B then locate N bit k B u
      else locate N bit k l (B-1)
    else l

theorem locate_correct (p q : ℕ) (odd : p%2=1) (k l u : ℕ)
    (hl : p<l) (h₁ : l≤q) (h₂ : q≤u) (span : u-l<2^k) :
    locate (p*q) (carry p q) k l u=q := by
  induction k generalizing l u with
  | zero => simp [locate]; simp at span; omega
  | succ k ih =>
    by_cases h : l<u
    · simp only [locate,if_pos h]
      let B := (l+u+1)/2
      have hp : p<B := by dsimp [B]; omega
      have hq : q<2*B := by dsimp [B]; omega
      have he := cut hp odd hq
      rw [pow_succ] at span
      split
      next hi =>
        have hl' : B≤q := he.mp hi
        exact ih B u hp hl' h₂ (by dsimp [B]; omega)
      next hi =>
        have hr : q<B := Nat.lt_of_not_ge (fun hh => hi (he.mpr hh))
        exact ih l (B-1) hl h₁ (by omega) (by dsimp [B]; omega)
    · simp [locate,h]; omega

def fromProduct (N : ℕ) (bit : ℕ → ℕ) :=
  locate N bit (N.log2+1) (N.sqrt+1) (N/3)

theorem all_distinct_odd_semiprimes {p q : ℕ} (p₃ : 3≤p) (hp : p%2=1) (less : p<q) :
    fromProduct (p*q) (carry p q)=q := by
  apply locate_correct p q hp
  · have h := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p less.le)
    omega
  · have h := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right less (by omega : 0<q))
    omega
  · apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
    simpa [mul_comm] using Nat.mul_le_mul_right q p₃
  · exact lt_of_le_of_lt (le_trans (Nat.sub_le ..) (Nat.div_le_self ..)) Nat.lt_log2_self

/-- Any threshold in a gap in the admissible q values carries the same direction. -/
theorem gap_cut {p q a b B : ℕ} (hp : p<a+1) (odd : p%2=1)
    (hq : q<2*(a+1)) (left : a<B) (right : B≤b) (gap : q≤a ∨ b≤q) :
    ((p*q/B)%2 ≠ carry p q B) ↔ b≤q := by
  rw [cut (p:=p) (q:=q) (B:=B) (by omega) odd (by omega)]
  omega

/-- The counts of right and left votes add to the sample size. Fewer than
    half corrupted answers are sufficient on either side of the cut. -/
theorem majority_correct (n right errors : ℕ) (truth : Bool) (half : 2*errors<n)
    (h : if truth then n-right≤errors else right≤errors) :
    decide (n<2*right)=truth := by
  cases truth <;> simp_all <;> omega

end Bridge
