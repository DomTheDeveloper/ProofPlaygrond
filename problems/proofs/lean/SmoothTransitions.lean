import Mathlib.Tactic
/-! # Arithmetic lemmas for smooth transitions
Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization of these lemmas: Dom the Developer.
The written finiteness argument also uses the published S-unit theorem.
-/
namespace SmoothTransitions
theorem scale_bound {K m s y p : ℕ} (hp : 0 < p) (hk : 1 ≤ K)
    (edge : K*m+1 = (K-1)*s+y) (active : 1<y)
    (abundance : (p+1)*m ≤ p*s) : K ≤ p := by
  have h : (K-1)*s < K*m := by omega
  have hh := Nat.mul_lt_mul_of_pos_left h hp
  have hhh := Nat.mul_le_mul_left (K-1) abundance
  have he : K=K-1+1 := by omega
  by_contra! wrong
  have lower := Nat.mul_le_mul_right m (show p ≤ K-1 by omega)
  nlinarith [show (K-1)*p*m+p*m = p*(K*m) by
    nth_rw 2 [he]; ring]
theorem expansion {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℤ) :
    (∏ i ∈ s, (z i-1)) =
    ∑ t ∈ s.powerset, (-1:ℤ)^(s.card-t.card)*(∏ i ∈ t, z i) := by
  classical
  simp only [sub_eq_add_neg, Finset.prod_add, Finset.prod_const]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht), mul_comm]

theorem linear_coefficient {p c s : ℕ} (hp : p.Prime)
    (hc : ¬ p ∣ 4*c) : 4*c*(p-1) ≠ p*s := by
  intro e
  have hd : p ∣ 4*c*(p-1) := ⟨s,e⟩
  have hh := (hp.dvd_mul.mp hd).resolve_left hc
  have hle := Nat.le_of_dvd (show 0<p-1 by have := hp.two_le; omega) hh
  have htwo := hp.two_le
  omega
#print axioms scale_bound
#print axioms expansion
#print axioms linear_coefficient
end SmoothTransitions
