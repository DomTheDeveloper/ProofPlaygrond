import Capacity
import Research.Lower
import Mathlib.NumberTheory.Chebyshev

/-! Connect the archived block lower bound and mathlib's prime estimate directly
to the capacity identity. The sole remaining input is the published fixed-petal
exponential sunflower theorem, stated in its original finite-set form. -/
namespace SunflowerCapacity
open Finset Filter Real
open scoped Topology

private theorem no_indexed {r : ℕ} {F : Finset (Finset Layer)} (free : Free r F) :
    ¬ GcdBlocks.HasSunflower r F := by
  rintro ⟨g,inj,mem,K,hK⟩
  let G := Finset.univ.image g
  apply free
  refine ⟨G,?_,?_,K,?_⟩
  · exact fun A ha => by obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact mem i
  · simp [G,Finset.card_image_of_injective _ inj]
  · intro A ha B hb diff
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact hK i j (fun eq => diff (congrArg g eq))

theorem block_lower {r : ℕ} (hr : 3 ≤ r) : BlockLower r := by
  classical
  intro k q hk hq hfamily c hc hcq
  obtain ⟨F,hcF,hu,free⟩ := hfamily
  have hf := no_indexed free
  let U := F.biUnion id
  let emb : ↥U ↪ Layer := Function.Embedding.subtype _
  let restrict (E : Finset Layer) := E.preimage emb emb.injective.injOn
  have undo (E : Finset Layer) (hE : E ∈ F) : (restrict E).map emb = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hy
    · intro hx
      have hU : x ∈ U := mem_biUnion.mpr ⟨E,hE,hx⟩
      refine mem_map.mpr ⟨⟨x,hU⟩, ?_, rfl⟩
      exact mem_preimage.mpr hx
  let G := F.image restrict
  have hinj : Set.InjOn restrict (↑F : Set (Finset Layer)) := by
    intro E hE D hD he
    exact (undo _ hE).symm.trans ((congrArg (Finset.map emb) he).trans (undo _ hD))
  have hG : G.card = q := (card_image_of_injOn hinj).trans hcF
  have hgu : ∀ E ∈ G, E.card = k := by
    intro E hE
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hE
    have he := congrArg Finset.card (undo D hD)
    exact (by simpa only [Finset.card_map] using he : (restrict D).card = D.card).trans (hu D hD)
  have hgf : ¬ GcdBlocks.HasSunflower r G := by
    rintro ⟨g,gi,gm,K,hK⟩
    refine hf ⟨fun i => (g i).map emb, (Finset.map_injective emb).comp gi, ?_, K.map emb, ?_⟩
    · intro i
      obtain ⟨D,hD,he⟩ := mem_image.mp (gm i)
      change (g i).map emb ∈ F
      rwa [← he, undo D hD]
    · intro i j hij
      rw [← Finset.map_inter, hK i j hij]
  have witness := Erdos535.template_squarefree_of_prime_count
    (fun hx => Chebyshev.pi_ge' hx) (show 2 ≤ r by omega) G hk
    (by rwa [hG]) hgu hgf hc (by rwa [hG])
  filter_upwards [witness] with N h
  obtain ⟨A,hA,sf,ha,card⟩ := h
  refine card.trans (Nat.cast_le.mpr (le_csSup ?_ ?_ : A.card ≤ extremum r N true))
  · exact ⟨N,fun _ ⟨D,hD,_,_,hd⟩ => hd ▸ (by simpa using card_le_card hD)⟩
  · refine ⟨A,hA,?_,fun _ => sf,rfl⟩
    intro S hS hSc ⟨d,hd⟩
    let e : Fin r ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hSc)).symm
    let a (i : Fin r) : ℕ := (e i).val
    have inj : Function.Injective a := Subtype.val_injective.comp e.injective
    exact ha ⟨a,inj,fun i => hS (e i).property,d,fun i j hij =>
      hd (e i).property (e j).property (fun eq => hij (inj eq))⟩

/-- The fixed-petal bound in its usual uniform finite-set form. -/
def ExponentialSunflower (r : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ (k : ℕ) (F : Finset (Finset Layer)),
    (∀ A ∈ F, A.card = k) → B^k < F.card →
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset Layer,
      ∀ A ∈ G, ∀ D ∈ G, A ≠ D → A ∩ D = K

/-- The two arithmetic limits follow from the finite sunflower theorem alone. -/
theorem sharp_capacity {r : ℕ} (hr : 3 ≤ r) (sunflower : ExponentialSunflower r) :
    Tendsto (normal r false) atTop (𝓝 (sigma r)) ∧
    Tendsto (normal r true) atTop (𝓝 (sigma r)) := by
  obtain ⟨B,hB,h⟩ := sunflower
  apply capacity_limits hr hB _ (block_lower hr)
  rintro k q ⟨F,hF,hu,hfree⟩
  by_contra! large
  apply hfree
  exact h k F hu (by rwa [hF])

end SunflowerCapacity
