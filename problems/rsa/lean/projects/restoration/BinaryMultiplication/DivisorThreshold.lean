module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DivisorThreshold

/-- Existence of a small prime divisor is a monotone decision problem. -/
def HasSmallPrime (n t : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≤ t

theorem threshold_iff {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    HasSmallPrime n t ↔ n.minFac ≤ t := by
  constructor
  · rintro ⟨p,hp,hdiv,hpt⟩
    exact (Nat.minFac_le_of_dvd hp.two_le hdiv).trans hpt
  · intro ht
    exact ⟨n.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,ht⟩

/-- Binary search with an explicitly counted call to the supplied Boolean oracle. -/
def bisect (ask : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | fuel+1, lo, hi =>
    if lo=hi then (lo,0)
    else
      let mid := (lo+hi)/2
      let (v,calls) := if ask mid then bisect ask fuel lo mid else bisect ask fuel (mid+1) hi
      (v,calls+1)

theorem bisect_spec (ask : ℕ → Bool) (key : ℕ) (hq : ∀ t, ask t = true ↔ key ≤ t)
    (fuel lo hi : ℕ) (hl : lo ≤ key) (hu : key ≤ hi) (hs : hi-lo < 2^fuel) :
    (bisect ask fuel lo hi).1 = key ∧ (bisect ask fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at hs; change lo=key ∧ 0≤0; omega
  | succ fuel ih =>
    by_cases he : lo=hi
    · simp [bisect,he]; omega
    · let mid := (lo+hi)/2
      rw [pow_succ] at hs
      by_cases hq' : ask mid = true
      · have hhi := (hq mid).mp hq'
        have hgap : mid-lo < 2^fuel := by unfold mid; omega
        have h := ih lo mid hl hhi hgap
        simpa only [bisect, he, ite_false,mid,hq',ite_true,Nat.add_le_add_iff_right] using h
      · have hlow : mid+1 ≤ key := by exact Nat.lt_of_not_ge (fun h => hq' ((hq mid).mpr h))
        have hgap : hi-(mid+1) < 2^fuel := by unfold mid; omega
        have h := ih (mid+1) hi hlow hu hgap
        simpa [bisect,he,mid,hq'] using h

/-- Counts calls only. The cost of implementing the threshold oracle is a separate issue. -/
theorem leastFactor_with_oracle (n : ℕ) (hn : 2 ≤ n) (ask : ℕ → Bool)
    (hq : ∀ t, ask t = true ↔ HasSmallPrime n t) :
    (bisect ask (n-2).size 2 n).1 = n.minFac ∧ (bisect ask (n-2).size 2 n).2 ≤ (n-2).size := by
  exact bisect_spec ask _ (fun t => (hq t).trans (threshold_iff hn t)) _ _ _
    (Nat.minFac_prime (by omega : n ≠ 1)).two_le (Nat.minFac_le (by omega)) (Nat.lt_size_self _)

theorem semiprime_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (horder : p ≤ q) :
    (p*q).minFac=p := by
  have hn : 2 ≤ p*q := by
    have h₁ := hp.two_le; have h₂ := hq.two_le
    have h := Nat.mul_le_mul h₁ h₂; omega
  have hmin := Nat.minFac_prime (by omega : p*q ≠ 1)
  apply Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  rcases hmin.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h|h
  · rcases (Nat.dvd_prime hp).mp h with h|h <;> have := hmin.two_le <;> omega
  · rcases (Nat.dvd_prime hq).mp h with h|h <;> have := hmin.two_le <;> omega

theorem semiprime_with_oracle {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (horder : p ≤ q)
    (ask : ℕ → Bool) (hask : ∀ t, ask t = true ↔ HasSmallPrime (p*q) t) :
    let out := bisect ask (p*q-2).size 2 (p*q)
    out.1 = p ∧ (p*q)/out.1 = q ∧ out.2 ≤ (p*q-2).size := by
  have hlow := Nat.mul_le_mul hp.two_le hq.two_le
  obtain ⟨h,calls⟩ := leastFactor_with_oracle (p*q) (by omega) ask hask
  rw [semiprime_minFac hp hq horder] at h
  exact ⟨h,by rw [h,Nat.mul_div_cancel_left _ hp.pos],calls⟩

end DivisorThreshold
