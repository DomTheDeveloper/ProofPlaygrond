module

public import Research.Main
public import Research.Rank

/-! A template on an infinite ambient space also gives the asymptotic arithmetic bound. -/
@[expose] public section
namespace Erdos535
open Filter Real Finset SunflowerResearch

/-- Any attainable rank-k extremal example with q members supplies coefficients below log(q)/k. -/
theorem lower_of_free_rank {r k q : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hq : 1 < q)
    (hfamily : FreeAtRank r k q) {c : ℝ} (hc : 0 < c) (hcq : c < log (q:ℝ)/(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^(c/log (log N)) ≤ (f r N : ℝ) := by
  classical
  obtain ⟨F, hcF, hu, hf⟩ := hfamily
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
  have witness := template_squarefree_eventually hr G hk (by rwa [hG]) hgu hgf hc (by rwa [hG])
  filter_upwards [witness] with N h
  obtain ⟨A,hA,_,ha,hcA⟩ := h
  exact hcA.trans (Nat.cast_le.mpr (card_le_f_of_no_tuple (le_refl r) hA ha))

/-- With the published rank-two extremal construction, the coefficient is log(g(r))/2. -/
theorem lower_of_semiprime_extremum {r : ℕ} (hr : 2 ≤ r) (hq : 1 < pairExtremum r)
    (hfamily : FreeAtRank r 2 (pairExtremum r)) {c : ℝ} (hc : 0 < c)
    (ht : c < log (pairExtremum r : ℝ)/2) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^(c/log (log N)) ≤ (f r N : ℝ) :=
  lower_of_free_rank hr (by decide) hq hfamily hc (by simpa using ht)

end Erdos535
