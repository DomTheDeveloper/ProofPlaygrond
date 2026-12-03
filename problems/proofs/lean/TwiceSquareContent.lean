import SquareExclusion

/-! # Common divisors of twice-square successors of twice prime squares

Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization: Dom the Developer.
-/

namespace A362684

/-- An integral solution of the positive Pell norm equation has one of two
residue pairs. Multiplication by 3 - √8 reduces every solution to a seed. -/
private theorem pell_parity (y x : ℕ) (h : x^2 = 8*y^2 + 73) :
    x % 4 = if y % 2 = 1 then 1 else 3 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hs : y < 9
    · have hx : x < 25 := by
        by_contra! hx
        nlinarith [Nat.mul_le_mul hx hx,
          Nat.mul_le_mul (show y ≤ 8 by omega) (show y ≤ 8 by omega)]
      have base : ∀ a : Fin 9, ∀ b : Fin 25, b.val^2 = 8*a.val^2+73 →
          b.val%4 = if a.val%2=1 then 1 else 3 := by decide
      exact base ⟨y,hs⟩ ⟨x,hx⟩ h
    · have hi : x ≤ 3*y := by
        by_contra! hi
        nlinarith [Nat.mul_le_mul hi.le hi.le,
          Nat.mul_le_mul (show 9 ≤ y by omega) (show 9 ≤ y by omega)]
      have lo : 2*y < x := by
        by_contra! lo
        nlinarith [Nat.mul_le_mul lo lo]
      have hpos : 8*y ≤ 3*x := by
        by_contra! ht
        nlinarith [Nat.mul_le_mul ht.le ht.le]
      let v := 3*y - x
      let u := 3*x - 8*y
      have hv : v+x=3*y := by dsimp [v]; omega
      have hu : u+8*y=3*x := by dsimp [u]; omega
      have red : u^2=8*v^2+73 := by
        zify at h hv hu ⊢
        linear_combination h + ((u:ℤ)-8*y+3*x)*hu - 8*((v:ℤ)-x+3*y)*hv
      have smaller := ih v (by omega) u red
      have oddx : x%2=1 := by
        have he := congrArg (fun a : ℕ => a%2) h
        by_contra hn
        have : x%2=0 := by omega
        simp [pow_two, Nat.mul_mod, Nat.add_mod, this] at he
      split at smaller <;> split <;> omega

/-- Exactly the divisors of 72 divide every positive twice-square output
of the proper-factor step on twice an odd prime square. -/
theorem common_divisors_twice_square (d : ℕ) :
    (∀ p s : ℕ, p.Prime → p ≠ 2 → 0 < s →
      step (2*p^2) = 2*s^2 → d ∣ 2*s^2) ↔ d ∣ 72 := by
  constructor
  · intro h
    exact h 13 6 (by decide) (by decide) (by decide) (by decide)
  · intro hd p s hp hp2 hs hstep
    have h8 : 8 < p := by
      by_contra! h
      have tiny : ∀ a : Fin 9, a.val.Prime → a.val ≠ 2 → step (2*a.val^2) = 0 := by decide
      have z := tiny ⟨p,by omega⟩ hp hp2
      change step (2*p^2) = 0 at z
      rw [z] at hstep
      have : 0 < 2*s^2 := by positivity
      omega
    have eqn : p^2 = 2*s^2+7*p+6 := by
      have hid := prime_power_identity 1 p 2 hp hp2
      norm_num [Finset.sum_range_succ] at hid
      have hn : 2*p^2 ≠ 0 := by positivity
      simp only [step, ite_eq_right hn] at hstep
      have hpos : 0 < 2*s^2 := by positivity
      have hk : (2*(2*p^2)).divisors.sum id + 2*s^2 = 4*(2*p^2)+1 := by omega
      zify at hk ⊢
      simp only [id_eq] at hk
      nlinarith only [hid,hk]
    have ht : (2*p-7)^2 = 8*s^2+73 := by
      zify [show 7 ≤ 2*p by omega] at eqn ⊢
      linear_combination 4*eqn
    have par := pell_parity s (2*p-7) ht
    have hpo := hp.odd_of_ne_two hp2
    have heven : s%2=0 := by obtain ⟨k,hk⟩ := hpo; split at par <;> omega
    have hnr : p%3 ≠ 2 := by
      intro hr
      exact (square_exclusion p 2 hp h8 hr (by decide) s).2 hstep
    have hr : p%3 = 1 := by
      have hh : ¬3 ∣ p := fun h => by
        rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
      omega
    have hs3 : s%3=0 := by
      have hm := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
      have hcast : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3, hr]; rfl
      push_cast at hm
      rw [hcast] at hm
      have hh : ∀ x : ZMod 3, 1^2 = 2*x^2+7*1+6 → x=0 := by decide
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (hh s hm))
    have hs6 : 6 ∣ s := by omega
    obtain ⟨k,rfl⟩ := hs6
    apply dvd_trans hd
    exact ⟨k^2,by ring⟩

/-- Every positive twice-square successor in this family goes to zero. -/
theorem twice_square_next_zero (p s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : 0 < s)
    (h : step (2*p^2) = 2*s^2) : step (2*s^2) = 0 := by
  obtain ⟨k,hk⟩ := (common_divisors_twice_square 72).2 dvd_rfl p s hp hp2 hs h
  have hn : 0 < 2*s^2 := by positivity
  rw [hk] at hn ⊢
  have subset : ({1,24*k,48*k,72*k,144*k} : Finset ℕ) ⊆ (2*(72*k)).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨6,by ring⟩
    · exact ⟨3,by ring⟩
    · exact ⟨2,by ring⟩
    · exact ⟨1,by ring⟩
  have lower := Finset.sum_le_sum_of_subset (f := id) subset
  have total : ({1,24*k,48*k,72*k,144*k} : Finset ℕ).sum id = 4*(72*k)+1 := by
    simp [Finset.sum_insert, show 1 ≠ 24*k by omega, show 1 ≠ 48*k by omega,
      show 1 ≠ 72*k by omega, show 1 ≠ 144*k by omega, show 24*k ≠ 48*k by omega,
      show 24*k ≠ 72*k by omega, show 24*k ≠ 144*k by omega, show 48*k ≠ 72*k by omega,
      show 48*k ≠ 144*k by omega, show 72*k ≠ 144*k by omega]
    omega
  rw [total] at lower
  simpa only [step, ite_eq_right hn.ne'] using Nat.sub_eq_zero_of_le lower

#print axioms common_divisors_twice_square
#print axioms twice_square_next_zero
end A362684
