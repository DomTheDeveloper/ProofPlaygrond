import Chain
import Mathlib.Logic.Embedding.Set

/-! # Exhaustive failure decomposition at arbitrary residual budgets -/
namespace Antiprime.ArbitraryBudget

private theorem killed_final {K : Type*} [Group K] (w : K) {j u s k : ℕ}
    (hj : j ≤ s) (hw : (w^u)^(2^j)=1) : w^(u*2^s*k)=1 := by
  have he : (w^u)^(2^s)=1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one hw) (pow_dvd_pow 2 hj))
  rw [←pow_mul] at he
  rw [pow_mul,he,one_pow]

/-- Even if a residual order exceeds the budget, the actual group-power experiment
has precisely two disjoint ways to miss. The first is simultaneous survival
through the entire schedule. The second is a tie in the initial dyadic checks
after both endpoints have reached the identity. -/
theorem miss_iff_disjoint_cases {G H : Type*} [Group G] [Group H]
    (x : G) (y : H) (u s : ℕ) (steps : List ℕ)
    (cop : (orderOf (x^(u*2^s))).Coprime (orderOf (y^(u*2^s))))
    (hs : ∀ z ∈ steps, Stage.primePower z) :
    ¬Chain.wins x y u s steps ↔
      (x^(u*2^s*steps.prod) ≠ 1 ∧ y^(u*2^s*steps.prod) ≠ 1) ∨
      (x^(u*2^s)=1 ∧ y^(u*2^s)=1 ∧ orderOf (x^u)=orderOf (y^u)) := by
  classical
  have residual := Stage.checkpoints_separate_iff cop 1 steps hs
  simp only [Nat.one_mul,orderOf_dvd_iff_pow_eq_one,pow_one] at residual
  unfold Chain.wins
  rw [residual, ←pow_mul x (u*2^s) steps.prod, ←pow_mul y (u*2^s) steps.prod]
  constructor
  · intro miss
    by_cases e1 : x^(u*2^s)=1 ∧ y^(u*2^s)=1
    · right
      refine ⟨e1.1,e1.2,?_⟩
      apply (Chain.equal_records (x^u) (y^u) s (by simpa [←pow_mul] using e1.1)
        (by simpa [←pow_mul] using e1.2)).mp
      intro j hj
      have hsep : ¬Stage.separates ((x^u)^(2^j)=1) ((y^u)^(2^j)=1) :=
        fun h => miss (Or.inl ⟨j,hj,h⟩)
      unfold Stage.separates at hsep
      tauto
    · left
      tauto
  · rintro (⟨hxf,hyf⟩ | ⟨hxe,hye,eq⟩) (⟨j,hj,hsep⟩ | hr)
    · unfold Stage.separates at hsep
      rcases hsep with ⟨hx,_⟩ | ⟨hy,_⟩
      · exact hxf (killed_final x hj hx)
      · exact hyf (killed_final y hj hy)
    · tauto
    · unfold Stage.separates at hsep
      simp only [←orderOf_dvd_iff_pow_eq_one,eq] at hsep
      tauto
    · tauto

private theorem survivor_card (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ) :
    Nat.card {x : G // x^n ≠ 1} = Nat.card G - (Nat.card G).gcd n := by
  classical
  let _ := Fintype.ofFinite G
  have kerCount : Nat.card {x : G // x^n=1} = (Nat.card G).gcd n := by
    simpa using Antiprimes.Residual.equal_power_fibers n (1 : G)
  simp only [Nat.card_eq_fintype_card] at kerCount ⊢
  rw [← kerCount,Fintype.card_subtype_compl (fun x : G => x^n=1)]

/-- The number of actual group points failing equals the final both-live count
plus the joint endpoint/order tie count. The latter is independent of the
residual budget. -/
theorem card_misses (G H : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    [CommGroup H] [Finite H] [IsCyclic H] (u s : ℕ) (steps : List ℕ)
    (cop : (Nat.card (powMonoidHom (u*2^s) : G →* G).range).Coprime
      (Nat.card (powMonoidHom (u*2^s) : H →* H).range))
    (hs : ∀ z ∈ steps, Stage.primePower z) :
    let E := u*2^s
    Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} =
      (Nat.card G - (Nat.card G).gcd (E*steps.prod)) *
      (Nat.card H - (Nat.card H).gcd (E*steps.prod)) +
      Nat.card {z : G×H // z.1^E=1 ∧ z.2^E=1 ∧ orderOf (z.1^u)=orderOf (z.2^u)} := by
  classical
  dsimp only
  let E := u*2^s
  let P (z : G×H) := z.1^(E*steps.prod) ≠ 1 ∧ z.2^(E*steps.prod) ≠ 1
  let Q (z : G×H) := z.1^E=1 ∧ z.2^E=1 ∧ orderOf (z.1^u)=orderOf (z.2^u)
  have disj : Disjoint P Q := by
    intro f hf hg z h
    have hP := hf z h
    have hQ := hg z h
    exact hP.1 (by rw [pow_mul,hQ.1,one_pow])
  have eqv := Equiv.subtypeEquivRight (fun z : G×H =>
    miss_iff_disjoint_cases z.1 z.2 u s steps
      ((cop.of_dvd_left (Subgroup.orderOf_dvd_natCard (powMonoidHom (u*2^s) : G →* G).range ⟨z.1,rfl⟩)).of_dvd_right
        (Subgroup.orderOf_dvd_natCard (powMonoidHom (u*2^s) : H →* H).range ⟨z.2,rfl⟩)) hs)
  have split : Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} =
      Nat.card {z // P z}+Nat.card {z // Q z} := by
    exact (Nat.card_congr (eqv.trans (subtypeOrEquiv P Q disj))).trans
      Nat.card_sum
  rw [split]
  congr 1
  rw [←survivor_card G, ←survivor_card H, ←Nat.card_prod]
  exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun x : G => x^(E*steps.prod)≠1)
      (q := fun y : H => y^(E*steps.prod)≠1))

end Antiprime.ArbitraryBudget
