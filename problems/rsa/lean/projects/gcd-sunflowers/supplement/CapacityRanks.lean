import CapacityBridge

namespace SunflowerCapacity
open Finset Real Filter
open scoped Topology Classical

private def points (k : ℕ) : Finset Layer :=
  (range k).map ⟨fun n => ⟨n,0⟩,fun _ _ h => congrArg Sigma.fst h⟩

private theorem one_attains {r : ℕ} (hr : 3 ≤ r) (k : ℕ) : Attainable r k 1 := by
  refine ⟨{points k},by simp,by simp [points],?_⟩
  rintro ⟨G,hG,hc,_⟩
  have := card_le_card hG
  simp at this
  omega

theorem rank_one {r : ℕ} (hr : 3 ≤ r) : H r 1 = r-1 := by
  have exists_size : Attainable r 1 (r-1) := by
    let F := (points (r-1)).image (fun p => ({p} : Finset Layer))
    have size : F.card = r-1 := by simp [F,points,card_image_of_injective _ singleton_injective]
    refine ⟨F,size,?_,?_⟩
    · intro E hE
      obtain ⟨p,_,rfl⟩ := mem_image.mp hE
      simp
    rintro ⟨G,hG,hc,_⟩
    have := card_le_card hG
    omega
  apply IsGreatest.csSup_eq
  refine ⟨exists_size,?_⟩
  rintro q ⟨F,hq,hu,free⟩
  by_contra! large
  obtain ⟨G,hG,hc⟩ := exists_subset_card_eq (show r ≤ F.card by omega)
  apply free
  refine ⟨G,hG,hc,∅,?_⟩
  intro A ha B hb ne
  obtain ⟨a,rfl⟩ := card_eq_one.mp (hu A (hG ha))
  obtain ⟨b,rfl⟩ := card_eq_one.mp (hu B (hG hb))
  have ab : a ≠ b := fun eq => ne (congrArg singleton eq)
  simp [ab]

/-- Taking a supremum over attainable sizes gives the same constant as taking
the normalized logarithm of the maximum at each rank. -/
theorem sigma_eq_rank_sup {r B : ℕ} (hr : 3 ≤ r)
    (bound : ∀ k q, Attainable r k q → q ≤ B^k) :
    sigma r = sSup {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = log (H r k) / k} := by
  have bounded (k : ℕ) : BddAbove {q : ℕ | Attainable r k q} := ⟨B^k,bound k⟩
  have att (k : ℕ) : Attainable r k (H r k) :=
    Nat.sSup_mem ⟨1,one_attains hr k⟩ (bounded k)
  have pos (k : ℕ) : 0 < H r k :=
    le_csSup (bounded k) (one_attains hr k)
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro x ⟨k,q,hk,hq,hf,rfl⟩
    refine ⟨_,⟨k,hk,rfl⟩,?_⟩
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    exact Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast (le_csSup (bounded k) hf : q ≤ H r k))
  · rintro y ⟨k,hk,rfl⟩
    exact ⟨_,⟨k,H r k,hk,pos k,att k,rfl⟩,le_rfl⟩

/-- This parameter is the universe-zero type of the published Lean theorem
OAI.Combinatorics.Sunflower.erdosRadoSunflower at 3344da59991e. -/
theorem limits_of_published_statement
    (published : ∀ (r : ℕ), 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧
      ∀ (k : ℕ) (α : Type) (F : Finset (Finset α)), (∀ A ∈ F, A.card = k) →
        C^k < F.card → ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
          ∀ A ∈ G, ∀ D ∈ G, A ≠ D → A ∩ D = K)
    {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (normal r false) atTop (𝓝 (sigma r)) ∧
    Tendsto (normal r true) atTop (𝓝 (sigma r)) := by
  obtain ⟨B,hB,h⟩ := published r hr
  apply sharp_capacity hr
  refine ⟨B,hB,?_⟩
  intro k F hu large
  obtain ⟨G,hG,size,K,hK⟩ := h k Layer F hu large
  refine ⟨G,hG,size,K,?_⟩
  intro A ha D hd diff
  rw [← hK A ha D hd diff]
  ext x
  simp only [Finset.mem_inter]

/-- Concrete reciprocal-sum instance used in the companion paper. -/
theorem four_product_sum : (1/10 + 1/14 + 1/15 + 1/21 : ℚ) = 2/7 := by norm_num

end SunflowerCapacity
