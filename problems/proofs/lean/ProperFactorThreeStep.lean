import SquareReturns

/-! # A sieve for starters of lifetime at least four
Source sequences by Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer.

The three-step inclusion and finite count are from the checked research file
at commit 5c3a6ddc20845bc03e0c05e68cd1553cbafff761. The final theorem
excludes multiples of three from the norm cofactor.
-/
namespace A362684Lifetimes.ThreeStepSieve
open Finset

/-- Prime-exponent characterization of positive Eisenstein norms. -/
def InertEven (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)
instance (n : ℕ) : Decidable (InertEven n) :=
  inferInstanceAs (Decidable (∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)))

private theorem even_reset {x : ℕ} (h : ResetStarter x) : Even x := by
  obtain ⟨k,m,_,hx⟩ := h.2.1
  rw [hx,pow_succ]; exact even_iff_two_dvd.mpr (by use 2^(2*k)*m; ring)

theorem three_step_alternatives {x : ℕ} (h : 2 < step^[3] x) :
    SquareShape x ∨ ResetStarter x := by
  rcases reset_in_two h with hx | hx
  · exact Or.inr hx
  · apply Or.inl
    apply square_of_even_successor _ (even_reset hx)
    by_contra! small
    exact (not_le_of_gt h) (terminal_iterates (show step x ≤ 2 by omega) 2)

private theorem inert_geom (p k : ℕ) (hp : p%3=2) :
    3 ∣ ∑ i ∈ range (2*k+2), p^i := by
  have base : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  induction k with
  | zero => simpa [sum_range_succ,add_comm] using base
  | succ k ih =>
    rw [show 2*(k+1)+2=(2*k+2+1)+1 by omega,sum_range_succ,sum_range_succ,pow_succ p (2*k+2)]
    rw [show (∑ i ∈ range (2*k+2), p^i)+p^(2*k+2)+p^(2*k+2)*p =
        (∑ i ∈ range (2*k+2), p^i) + p^(2*k+2)*(p+1) by ring]
    exact dvd_add ih (dvd_mul_of_dvd_right base _)

theorem inert_even_of_sigma {n : ℕ} (h : ¬ 3 ∣ n.divisors.sum id) : InertEven n := by
  intro p hp hr
  obtain ⟨_,_,nz⟩ := Nat.mem_primeFactors.mp hp
  by_contra! ne
  have oddv := Nat.not_even_iff_odd.mp ne
  obtain ⟨k,hk⟩ := oddv
  apply h
  change 3 ∣ ∑ d ∈ n.divisors, d
  rw [Nat.sum_divisors nz]
  apply dvd_trans _ (dvd_prod_of_mem (fun q => ∑ i ∈ range (n.factorization q+1), q^i) hp)
  rw [show n.factorization p+1 = 2*k+2 by omega]
  exact inert_geom p k hr

/-- A starter surviving three steps is a square, or twice an integer in
which every prime congruent to 2 modulo 3 occurs to even exponent. -/
theorem square_or_twice_norm {x : ℕ} (h : 2 < step^[3] x) :
    (∃ r, x=r^2) ∨ ∃ m, x=2*m ∧ InertEven m := by
  rcases three_step_alternatives h with hs | hx
  · obtain ⟨r,he|he⟩ := hs
    · exact Or.inl ⟨_,he⟩
    · refine Or.inr ⟨r^2,he,?_⟩
      intro p _ _
      simp [Nat.factorization_pow,even_iff_two_dvd]
  · obtain ⟨m,hm⟩ := even_reset hx
    have xeq : x=2*m := by omega
    refine Or.inr ⟨m,xeq,?_⟩
    intro p hp hr
    obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
    have pp : p ∈ (4*m).primeFactors := Nat.mem_primeFactors.mpr
      ⟨prime,dvd_mul_of_dvd_right dvd _,mul_ne_zero (by decide) nz⟩
    have even4 := inert_even_of_sigma hx.2.2
    rw [show 2*x=4*m by omega] at even4
    have hh := even4 p pp hr
    rw [show 4*m=2^2*m by ring,Nat.factorization_mul (by decide) nz,
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hh
    rw [Nat.even_iff] at hh ⊢
    omega

def count (P : ℕ → Prop) [DecidablePred P] (X : ℕ) := ((range X).filter P).card

/-- Finite count on the half-open interval [0,X). -/
theorem count_three (X : ℕ) :
    count (fun x => 2 < step^[3] x) X ≤ X.sqrt+1+count InertEven (X/2+1) := by
  let U := (range (X.sqrt+1)).image (fun r : ℕ => r^2)
  let V := ((range (X/2+1)).filter InertEven).image (fun m : ℕ => 2*m)
  have sub : (range X).filter (fun x => 2 < step^[3] x) ⊆ U ∪ V := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    have lt := mem_range.mp hx
    rcases square_or_twice_norm h with ⟨r,rfl⟩|⟨m,rfl,hm⟩
    · apply mem_union_left
      apply mem_image.mpr
      exact ⟨r,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by nlinarith))),rfl⟩
    · exact mem_union_right _ (mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (by simp)) card_image_le))

#print axioms square_or_twice_norm
#print axioms count_three
/-- A surviving starter is a square or twice a norm cofactor coprime to 3. -/
theorem square_or_twice_norm_away_three {x : ℕ} (h : 2 < step^[3] x) :
    (∃ r, x = r^2) ∨ ∃ m, x = 2*m ∧ InertEven m ∧ ¬ 3 ∣ m := by
  rcases square_or_twice_norm h with sq | ⟨m, hx, hm⟩
  · exact Or.inl sq
  · refine Or.inr ⟨m, hx, hm, fun hd => ?_⟩
    have h3 : 3 ∣ x := hx ▸ dvd_mul_of_dvd_right hd 2
    have hs : step x ≤ 2 := (triple_stops h3).trans (by decide)
    have ht := terminal_iterates hs 2
    change 2 < step (step (step x)) at h
    exact (Nat.not_lt_of_ge ht) h

#print axioms square_or_twice_norm_away_three
end A362684Lifetimes.ThreeStepSieve
