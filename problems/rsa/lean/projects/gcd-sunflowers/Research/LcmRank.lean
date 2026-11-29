module

public import Research.Rank
public import Research.Duality
public import Mathlib.Data.Finset.Max

/-! An equal-LCM tuple among integers with at most k prime factors has at most k+1 members. -/
@[expose] public section
namespace SunflowerResearch
open Finset ArithmeticFunction
open scoped Omega

/-- Each member except one has a distinct missing element in the largest member. -/
theorem constant_union_card {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (U : Finset α) {k : ℕ} (hk : ∀ E ∈ F, E.card ≤ k)
    (hu : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → E ∪ D = U) : F.card ≤ k+1 := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨b,hb,hmax⟩ := F.exists_max_image Finset.card hF
    let I := F.erase b
    have hm (a : ↥I) : a.val ∈ F := mem_of_mem_erase a.property
    have hn (a : ↥I) : a.val ≠ b := ne_of_mem_erase a.property
    have missing (a : ↥I) : ∃ x, x ∈ b ∧ x ∉ a.val := by
      by_contra! h
      exact hn a (Finset.eq_of_subset_of_card_le (show b ⊆ a.val from h) (hmax _ (hm a))).symm
    choose f inside outside using missing
    let g (a : ↥I) : ↥b := ⟨f a, inside a⟩
    have gi : Function.Injective g := by
      intro a c he
      by_contra hne
      have hu₁ := hu b hb a.val (hm a) (hn a).symm
      have hu₂ := hu a.val (hm a) c.val (hm c) (fun h => hne (Subtype.ext h))
      have hx : f a ∈ U := hu₁ ▸ Finset.mem_union_left a.val (inside a)
      rw [← hu₂] at hx
      have hc := (Finset.mem_union.mp hx).resolve_left (outside a)
      have same : f a = f c := congrArg Subtype.val he
      exact outside c (same ▸ hc)
    have hsize := Fintype.card_le_of_injective g gi
    simp only [Fintype.card_coe, I, card_erase_of_mem hb] at hsize
    have hbk := hk b hb
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp

theorem layers_union {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    layers a ∪ layers b = layers (a.lcm b) := by
  ext ⟨p,j⟩
  simp only [mem_union, mem_layers, Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff]
  tauto

/-- The bound applies to mixed ranks and permits repeated prime factors. -/
theorem equal_lcm_rank_bound {k r : ℕ} {A : Finset ℕ}
    (hk : ∀ a ∈ A, 0 < a ∧ Ω a ≤ k) (ht : Erdos856.HasEqualLcmTuple r A) : r ≤ k+1 := by
  classical
  obtain ⟨S,hS,hcard,L,hL⟩ := ht
  have hpos : ∀ a ∈ S, a ≠ 0 := fun a ha => (hk a (hS ha)).1.ne'
  have hu : ∀ E ∈ S.image layers, ∀ D ∈ S.image layers, E ≠ D → E ∪ D = layers L := by
    intro E hE D hD hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hE
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hD
    exact (layers_union (hpos _ ha) (hpos _ hb)).trans
      (congrArg layers (hL a ha b hb (fun he => hne (congrArg layers he))))
  have unif : ∀ E ∈ S.image layers, E.card ≤ k := by
    intro E hE
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hE
    exact (card_layers a).le.trans (hk a (hS ha)).2
  have h := constant_union_card _ _ unif hu
  rwa [Finset.card_image_of_injOn (fun _ ha _ hb he => layers_inj (hpos _ ha) (hpos _ hb) he),
    hcard] at h

end SunflowerResearch
