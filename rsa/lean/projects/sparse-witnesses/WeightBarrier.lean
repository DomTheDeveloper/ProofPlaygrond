import ChainWeight

namespace SparseWitness
open OrderSearch

/-- Folding the base-2^d blocks never increases their binary digit sum. -/
theorem mersenne_multiple (d x : Nat) (pd : 0<d) (px : 0<x) (dvd : (2^d-1)∣x) :
    d≤weight x := by
  let A:=2^d
  let R:=A-1
  have size : 1<A := Nat.one_lt_two_pow (by omega)
  have RA : R+1=A := by dsimp [R]; omega
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases low : x<A
    · have eq : x=R := by have := Nat.le_of_dvd px dvd; change R≤x at this; omega
      have w := weight_complement d x 0 (by change x+0+1=A; omega)
      simp only [weight_zero,Nat.add_zero] at w; omega
    · let hi := x/A
      let lo := x%A
      have loA : lo<A := Nat.mod_lt _ (by omega)
      have split : A*hi+lo=x := by
        dsimp [hi,lo]; rw [Nat.add_comm]; exact Nat.mod_add_div _ _
      have hiP : 0<hi := Nat.div_pos (by omega) (by omega)
      have id : x=R*hi+(hi+lo) := by rw [←split,←RA,Nat.add_mul,Nat.one_mul]; omega
      have stepP : 0<hi+lo := by omega
      have rh : 0<R*hi := Nat.mul_pos (by omega) hiP
      have step : hi+lo<x := by omega
      have covered : R∣R*hi+(hi+lo) := by rw [←id]; exact dvd
      have smaller := (Nat.dvd_add_iff_right (Nat.dvd_mul_right R hi)).mpr covered
      have got := ih (hi+lo) step stepP smaller
      have sub := weight_add hi lo
      rw [←split,weight_append d hi lo loA]
      omega

/-- The exact least binary weight of any separating exponent on this order pair. -/
theorem exact_minimum_weight (d : Nat) (pd : 1<d) :
    let r:=2^d-1
    let s:=2^(d+1)-1
    (Separates r s r ∧ weight r=d) ∧
    ∀ e, Separates r s e → d≤weight e := by
  let r:=2^d-1
  let s:=2^(d+1)-1
  have big := Nat.one_lt_two_pow (n:=d) (by omega)
  have small : r<s := by dsimp [r,s]; rw [Nat.pow_succ]; omega
  have pos : 0<r := by dsimp [r]; omega
  have base := weight_complement d r 0 (by dsimp [r]; omega)
  simp only [weight_zero,Nat.add_zero] at base
  refine ⟨⟨Or.inl ⟨Nat.dvd_refl _,fun h => ?_⟩,base⟩,?_⟩
  · have := Nat.le_of_dvd pos h; omega
  · intro e hit
    have ep : 0<e := by
      by_cases z : e=0
      · subst e; simp [Separates] at hit
      · omega
    rcases hit with ⟨h,_⟩|⟨h,_⟩
    · exact mersenne_multiple d e (by omega) ep h
    · have := mersenne_multiple (d+1) e (by omega) ep h; omega

end SparseWitness
#print axioms SparseWitness.exact_minimum_weight
