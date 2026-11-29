module

public import Research.Rank

/-! A private set of dummy labels pads each layer set to the same cardinality. -/
@[expose] public section
namespace SunflowerResearch
open Finset ArithmeticFunction
open scoped Omega

private def extraLabel (n : ℕ) : ℕ ↪ Layer where
  toFun i := ⟨0, Nat.pair n i⟩
  inj' := fun _ _ e => (Nat.pair_eq_pair.mp (congrArg (fun z : Layer => z.2) e)).2

private def extras (k n : ℕ) : Finset Layer := (range (k-Ω n)).map (extraLabel n)

private def padded (k n : ℕ) : Finset Layer := layers n ∪ extras k n

private theorem genuine {n : ℕ} {x : Layer} (hx : x ∈ layers n) : x.1 ≠ 0 := by
  obtain ⟨p,j⟩ := x
  change p ≠ 0
  rintro rfl
  have h := (mem_layers n 0 j).1 hx
  rw [Nat.factorization_zero_right] at h
  omega

private theorem artificial {k n : ℕ} {x : Layer} (hx : x ∈ extras k n) : x.1 = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  rfl

private theorem private_owner {k a b : ℕ} {x : Layer} (ha : x ∈ extras k a) (hb : x ∈ extras k b) :
    a = b := by
  obtain ⟨i,_,hi⟩ := mem_map.mp ha
  obtain ⟨j,_,hj⟩ := mem_map.mp hb
  exact (Nat.pair_eq_pair.mp (congrArg (fun z : Layer => z.2) (hi.trans hj.symm))).1

private theorem padded_card {k n : ℕ} (hn : Ω n ≤ k) : (padded k n).card = k := by
  have hd : Disjoint (layers n) (extras k n) :=
    disjoint_left.mpr (fun _ ha hb => genuine ha (artificial hb))
  rw [padded, card_union_of_disjoint hd, card_layers, extras, card_map, card_range]
  omega

private theorem recover_layers (k n : ℕ) :
    (padded k n).filter (fun x => x.1 ≠ 0) = layers n := by
  ext x
  simp only [padded, mem_filter, mem_union]
  exact ⟨fun ⟨ho,hn⟩ => ho.resolve_right (fun h => hn (artificial h)),
    fun h => ⟨Or.inl h,genuine h⟩⟩

private theorem padded_inter {k a b : ℕ} (hne : a ≠ b) :
    padded k a ∩ padded k b = layers a ∩ layers b := by
  ext x
  simp only [padded, mem_inter, mem_union]
  constructor
  · rintro ⟨ha | ha,hb | hb⟩
    · exact ⟨ha,hb⟩
    · exact (genuine ha (artificial hb)).elim
    · exact (genuine hb (artificial ha)).elim
    · exact (hne (private_owner ha hb)).elim
  · exact fun h => ⟨Or.inl h.1,Or.inl h.2⟩

/-- At most k factors, counted with multiplicity. -/
def FreeAtMostOmega (r k t : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = t ∧ (∀ n ∈ A, 0 < n ∧ Ω n ≤ k) ∧ ¬ GcdBlocks.HasGcdSubset r A

/-- The exact rank and mixed rank problems have the same attainable sizes. -/
theorem atMost_iff_rank {r k t : ℕ} (hr : 2 ≤ r) : FreeAtMostOmega r k t ↔ FreeAtRank r k t := by
  classical
  constructor
  · rintro ⟨A,hc,hu,hf⟩
    have hp : ∀ a ∈ A, a ≠ 0 := fun a ha => (hu a ha).1.ne'
    have inj : Set.InjOn (padded k) (↑A : Set ℕ) := by
      intro a ha b hb he
      apply layers_inj (hp a ha) (hp b hb)
      simpa only [recover_layers] using congrArg (fun U : Finset Layer => U.filter (fun x => x.1 ≠ 0)) he
    refine ⟨A.image (padded k), (card_image_of_injOn inj).trans hc, ?_, ?_⟩
    · intro E hE
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hE
      exact padded_card (hu a ha).2
    · rintro ⟨g,gi,gm,K,hK⟩
      have choose_a (i : Fin r) : ∃ a ∈ A, padded k a = g i := mem_image.mp (gm i)
      choose a ha he using choose_a
      have ai : Function.Injective a := fun i j hij =>
        gi ((he i).symm.trans ((congrArg (padded k) hij).trans (he j)))
      refine (free_layers hr hp hf) ⟨fun i => layers (a i), ?_, ?_, K, ?_⟩
      · exact fun i j eq => ai (layers_inj (hp _ (ha i)) (hp _ (ha j)) eq)
      · exact fun i => mem_image_of_mem _ (ha i)
      · intro i j hij
        rw [← padded_inter (k := k) (fun heq => hij (ai heq)), he i, he j]
        exact hK _ _ hij
  · intro h
    obtain ⟨A,hc,hu,hf⟩ := (omega_iff_rank hr).2 h
    exact ⟨A,hc,fun a ha => ⟨(hu a ha).1,(hu a ha).2.le⟩,hf⟩

end SunflowerResearch
