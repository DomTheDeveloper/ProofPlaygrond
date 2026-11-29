module

public import Research.Duality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Cartesian products of disjoint prime pools give equal-LCM-free families with
an exactly factorized reciprocal sum. The definition of the extremal function
is from FormalConjectures/ErdosProblems/856.lean (Apache 2.0). -/

@[expose] public section
namespace Erdos856

noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

private theorem sum_le_extremum {k N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ¬ HasEqualLcmTuple k A) : ∑ n ∈ A, (n : ℝ)⁻¹ ≤ f k N := by
  classical
  have hb : BddAbove {s : ℝ | ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k B ∧
      s = ∑ n ∈ B, (n : ℝ)⁻¹} := by
    refine ⟨∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹, ?_⟩
    rintro _ ⟨B, hB, _, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => by positivity)
  exact le_csSup hb ⟨A, hA, hfree, rfl⟩

section Pools
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
variable (lab : (Σ i, β i) ↪ ℕ) (hp : ∀ x, (lab x).Prime)

def primeChoice (w : ∀ i, β i) : ℕ := ∏ i, lab ⟨i,w i⟩

noncomputable def poolFamily : Finset ℕ := Finset.univ.image (primeChoice lab)

include hp

private theorem label_dvd (w : ∀ i, β i) (i : ι) (b : β i) :
    lab ⟨i,b⟩ ∣ primeChoice lab w ↔ b = w i := by
  classical
  unfold primeChoice
  rw [(hp ⟨i,b⟩).prime.dvd_finsetProd_iff _]
  constructor
  · rintro ⟨j, _, h⟩
    have he := lab.injective ((Nat.prime_dvd_prime_iff_eq (hp ⟨i,b⟩) (hp ⟨j,w j⟩)).mp h)
    cases he
    rfl
  · rintro rfl
    exact ⟨i, Finset.mem_univ _, dvd_refl _⟩

theorem primeChoice_injective : Function.Injective (primeChoice lab) := by
  intro u v he
  funext i
  apply (label_dvd lab hp v i (u i)).mp
  rw [← he]
  exact (label_dvd lab hp u i (u i)).mpr rfl


theorem pool_card : (poolFamily lab).card = ∏ i, Fintype.card (β i) := by
  classical
  rw [poolFamily, Finset.card_image_of_injective _ (primeChoice_injective lab hp), Finset.card_univ,
    Fintype.card_pi]

private theorem coordinate_rigidity (u v w : ∀ i, β i) {L : ℕ}
    (huv : (primeChoice lab u).lcm (primeChoice lab v) = L)
    (huw : (primeChoice lab u).lcm (primeChoice lab w) = L)
    (hvw : (primeChoice lab v).lcm (primeChoice lab w) = L) : u = v := by
  funext i
  have h₁ := (label_dvd lab hp u i (u i)).2 rfl
  have h₂ := (label_dvd lab hp v i (v i)).2 rfl
  have h₃ : lab ⟨i,u i⟩ ∣ (primeChoice lab v).lcm (primeChoice lab w) := by
    rw [hvw, ← huv]
    exact h₁.trans (Nat.dvd_lcm_left _ _)
  have h₄ : lab ⟨i,v i⟩ ∣ (primeChoice lab u).lcm (primeChoice lab w) := by
    rw [huw, ← huv]
    exact h₂.trans (Nat.dvd_lcm_right _ _)
  rcases (hp _).dvd_or_dvd (h₃.trans (Nat.lcm_dvd_mul _ _)) with h | h
  · exact (label_dvd lab hp v i _).1 h
  · rcases (hp _).dvd_or_dvd (h₄.trans (Nat.lcm_dvd_mul _ _)) with g | g
    · exact ((label_dvd lab hp u i _).1 g).symm
    · exact ((label_dvd lab hp w i _).1 h).trans ((label_dvd lab hp w i _).1 g).symm

theorem pool_no_equal_lcm {k : ℕ} (hk : 3 ≤ k) : ¬ HasEqualLcmTuple k (poolFamily lab) := by
  classical
  rintro ⟨S, hS, hs, L, hL⟩
  let e : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let z (i : Fin 3) : ℕ := (e (Fin.castLEEmb hk i)).val
  have zi : Function.Injective z :=
    Subtype.val_injective.comp (e.injective.comp (Fin.castLEEmb hk).injective)
  have hz (i : Fin 3) : z i ∈ S := (e (Fin.castLEEmb hk i)).property
  have hw (i : Fin 3) : ∃ u, primeChoice lab u = z i := by
    obtain ⟨u, _, h⟩ := Finset.mem_image.mp (hS (hz i))
    exact ⟨u, h⟩
  choose u hu using hw
  have hpair (i j : Fin 3) (hij : i ≠ j) : (primeChoice lab (u i)).lcm (primeChoice lab (u j)) = L := by
    rw [hu, hu]
    exact hL _ (hz i) _ (hz j) (fun he => hij (zi he))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have he := coordinate_rigidity lab hp (u 0) (u 1) (u 2) (hpair 0 1 h01)
    (hpair 0 2 (by decide)) (hpair 1 2 (by decide))
  exact h01 (zi ((hu 0).symm.trans ((congrArg (primeChoice lab) he).trans (hu 1))))

/-- The reciprocal mass factors exactly across the prime pools. -/
theorem pool_harmonic :
    ∑ n ∈ poolFamily lab, (n : ℝ)⁻¹ = ∏ i, ∑ b : β i, (lab ⟨i,b⟩ : ℝ)⁻¹ := by
  classical
  rw [poolFamily, Finset.sum_image (fun _ _ _ _ h => primeChoice_injective lab hp h), Fintype.prod_sum]
  simp [primeChoice]

/-- A finite, quantitative lower bound for the exact extremal function in Erdős #856. -/
theorem pool_lower_bound {k N : ℕ} (hk : 3 ≤ k) (B : ι → ℕ)
    (hb : ∀ i (b : β i), lab ⟨i,b⟩ ≤ B i) (hN : (∏ i, B i) ≤ N) :
    (∏ i, ∑ b : β i, (lab ⟨i,b⟩ : ℝ)⁻¹) ≤ f k N := by
  rw [← pool_harmonic lab hp]
  apply sum_le_extremum _ (pool_no_equal_lcm lab hp hk)
  intro x hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_Icc.mpr
  exact ⟨Finset.prod_pos (fun i _ => (hp ⟨i,u i⟩).pos),
    (Finset.prod_le_prod' (fun i _ => hb i (u i))).trans hN⟩

end Pools
end Erdos856
