import ProperFactorPredecessors
/-! # Square successors in the A362684 iteration

Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization: Dom the Developer.
The prime-power identity is imported from Dom the Developer's earlier
classification in DomTheDeveloper/math, PR 290.
-/
namespace A362684
open Finset
open scoped BigOperators

private theorem cube_injective {p : ℕ} [Fact p.Prime] (hr : p%3=2) {a b : ZMod p}
    (h : a^3=b^3) : a=b := by
  let k := p/3
  have H (x : ZMod p) : (x^3)^(2*k+1)=x := by
    rw [← pow_mul]
    have e : 3*(2*k+1)=(p-1)*2+1 := by dsimp [k]; omega
    rw [e,pow_succ,pow_mul]
    by_cases hz : x=0
    · simp [hz]
    · simp [ZMod.pow_card_sub_one_eq_one hz]
  rw [← H a, h, H]

private theorem successor_formula (p e : ℕ) (hp : p.Prime) (hp8 : 8 < p) :
    step (2*p^e)=2+(p-8)*∑ i ∈ range e, p^i := by
  let D := ∑ i ∈ range e, p^i
  have hid := prime_power_identity 1 p e hp (by omega)
  norm_num only [pow_one] at hid
  change 4*↑(2*p^e : ℕ)+1-↑((2*(2*p^e)).divisors.sum id) =
    2+((p:ℤ)-4*2)*(D:ℤ) at hid
  have hs : step (2*p^e)=2+(p-8)*D := by
    have hn : 2*p^e ≠ 0 := Nat.ne_of_gt (by positivity)
    simp only [step,ite_eq_right hn]
    have hc : ((p-8 : ℕ):ℤ)=(p:ℤ)-8 := by omega
    have h : 4*(2*p^e)+1=((2*(2*p^e)).divisors.sum id)+2+(p-8)*D := by
      zify; push_cast at hid ⊢; rw [hc]; linarith
    omega
  exact hs

theorem square_exclusion (p e : ℕ) (hp : p.Prime) (hp8 : 8 < p) (hr : p%3=2)
    (he : 0<e) (t : ℕ) :
    step (2*p^e) ≠ t^2 ∧ step (2*p^e) ≠ 2*t^2 := by
  let D := ∑ i ∈ range e, p^i
  have hs := successor_formula p e hp hp8
  change step (2*p^e)=2+(p-8)*D at hs
  rw [hs]
  constructor
  · intro h
    have h3 : (2+(p-8)*D)%3=2 := by rw [Nat.add_mod, Nat.mul_mod]; simp [show (p-8)%3=0 by omega]
    rw [h, pow_two, Nat.mul_mod] at h3
    have ht := Nat.mod_lt t (by decide : 0<3)
    interval_cases t%3 <;> norm_num at h3
  · intro h
    let : Fact p.Prime := ⟨hp⟩
    have hd : (D : ZMod p)=1 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      dsimp [D]
      rw [sum_range_succ', Nat.cast_add, Nat.cast_sum]
      simp [pow_succ]
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast [Nat.cast_sub (by omega : 8 ≤ p)] at hcast
    rw [hd, ZMod.natCast_self] at hcast
    let z : ZMod p := t
    have h2 : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3 : (3:ZMod p) ≠ 0 := by
      change ((3:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have H : 2*(z^2+3)=0 := by dsimp [z]; linear_combination -hcast
    have hz := (mul_eq_zero.mp H).resolve_left h2
    have heq : (z-1)^3=(-z-1)^3 := by linear_combination 2*z*hz
    have hh := cube_injective hr heq
    have zz : 2*z=0 := by linear_combination hh
    have := (mul_eq_zero.mp zz).resolve_left h2
    simp [this,h3] at hz

theorem no_consecutive (p e q f : ℕ) (hp : p.Prime) (hp8 : 8 < p)
    (hr : p%3=2) (he : 0<e) (hq : q%3=2) : step (2*p^e) ≠ 2*q^f := by
  intro H
  by_cases h : Even f
  · obtain ⟨j,rfl⟩ := h
    apply (square_exclusion p e hp hp8 hr he (q^j)).2
    simpa only [pow_add, pow_two] using H
  · have fodd : f=2*(f/2)+1 := by rw [Nat.even_iff] at h; omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) H
    rw [successor_formula p e hp hp8] at hcast
    have h8 : ((p-8 : ℕ) : ZMod 3)=0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero (by omega)
    have hq' : (q : ZMod 3)=2 := by
      rw [← ZMod.natCast_mod q 3, hq]; rfl
    push_cast at hcast
    rw [h8, hq', fodd, pow_succ, pow_mul] at hcast
    rw [show (2:ZMod 3)^2=1 by decide, one_pow] at hcast
    exact (by decide : ¬ ((2:ZMod 3)+0*0=2*(1*2))) (by simpa using hcast)

#print axioms no_consecutive
#print axioms square_exclusion
end A362684
