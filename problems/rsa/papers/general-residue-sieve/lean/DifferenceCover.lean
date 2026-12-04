import Init

/-! A rectangular set of two lists with w entries each covers every positive
    difference up to w². Combining this with the period separator gives a
    deterministic integer divisor window and a bounded multiplicative order window. -/
namespace DifferenceCover

/-- The first list is 0,...,w-1. The second is w,2w,...,w². -/
def marked (w t : Nat) : Prop :=
  t < w ∨ ∃ i, 1 ≤ i ∧ i ≤ w ∧ t = i*w

theorem cover {d w : Nat} (hw : 0 < w) (hd : 0 < d) (bound : d ≤ w*w) :
    ∃ a b, a < w ∧ marked w b ∧ b = a+d := by
  let k := (d-1)/w
  let rem := (d-1)%w
  have hr : rem < w := Nat.mod_lt _ hw
  have hk : k < w := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
  have decomp : rem + k*w = d-1 := by
    simpa [rem, k, Nat.mul_comm] using Nat.mod_add_div (d-1) w
  refine ⟨w-1-rem, (k+1)*w, by omega, Or.inr ⟨k+1, Nat.succ_le_succ (Nat.zero_le k), Nat.succ_le_of_lt hk, rfl⟩, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem mark_bound {w t : Nat} (hw : 0 < w) (ht : marked w t) : t ≤ w*w := by
  rcases ht with small | ⟨i, _, hi, rfl⟩
  · have h : 1*w ≤ w*w := Nat.mul_le_mul_right w hw
    simp only [Nat.one_mul] at h
    omega
  · exact Nat.mul_le_mul_right _ hi

/-- A period mismatch appears exactly when at least one period fits in the window. -/
theorem distinguish {r s w : Nat} (hr : 0 < r) (hs : 0 < s) (hw : 0 < w) :
    (∃ a b, marked w a ∧ marked w b ∧ a < b ∧
       ((r ∣ b-a ∧ ¬ s ∣ b-a) ∨ (s ∣ b-a ∧ ¬ r ∣ b-a))) ↔
        r ≠ s ∧ min r s ≤ w*w := by
  constructor
  · rintro ⟨a,b,_,hb,hab,hit⟩
    have pos : 0 < b-a := by omega
    have upper := mark_bound hw hb
    rcases hit with ⟨div,miss⟩ | ⟨div,miss⟩
    · have le := Nat.le_of_dvd pos div
      have small := Nat.min_le_left r s
      exact ⟨fun eq => miss (eq ▸ div), by omega⟩
    · have le := Nat.le_of_dvd pos div
      have small := Nat.min_le_right r s
      exact ⟨fun eq => miss (eq.symm ▸ div), by omega⟩
  · rintro ⟨hne,hmin⟩
    have hpos := Nat.lt_min.mpr ⟨hr,hs⟩
    obtain ⟨a,b,ha,hb,eq⟩ := cover hw hpos hmin
    have sub : b-a = min r s := by omega
    refine ⟨a,b,Or.inl ha,hb,by omega,?_⟩
    rw [sub]
    by_cases lt : r < s
    · rw [Nat.min_eq_left (Nat.le_of_lt lt)]
      exact Or.inl ⟨Nat.dvd_refl _,fun h => (Nat.not_le_of_lt lt) (Nat.le_of_dvd hr h)⟩
    · have lt' : s < r := by omega
      rw [Nat.min_eq_right (Nat.le_of_lt lt')]
      exact Or.inr ⟨Nat.dvd_refl _,fun h => (Nat.not_le_of_lt lt') (Nat.le_of_dvd hs h)⟩

end DifferenceCover
