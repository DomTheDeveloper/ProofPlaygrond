import AntiprimeProbability

/-! # Identity splits on the literal sequence of group powers

The public exponent E is u * 2^s, with u the odd part in the intended
application. The first disjunct below represents all dyadic prefix checks;
the second represents the cumulative prime-power residual stage.
-/
namespace Antiprime.Chain

def wins {G H : Type*} [Group G] [Group H]
    (x : G) (y : H) (u s : ℕ) (steps : List ℕ) : Prop :=
  (∃ j ≤ s, Stage.separates ((x^u)^(2^j)=1) ((y^u)^(2^j)=1)) ∨
  (∃ k ∈ Stage.checkpoints 1 steps,
    Stage.separates ((x^(u*2^s))^k=1) ((y^(u*2^s))^k=1))

/-- Once both elements are killed at the last dyadic checkpoint, their
entire identity records agree exactly when their orders agree. No
hypothesis on ambient group cardinalities or cyclicity is required. -/
theorem equal_records {G H : Type*} [Group G] [Group H] (x : G) (y : H)
    (s : ℕ) (hx : x^(2^s)=1) (hy : y^(2^s)=1) :
    (∀ j ≤ s, x^(2^j)=1 ↔ y^(2^j)=1) ↔ orderOf x=orderOf y := by
  constructor
  · intro h
    have dx := orderOf_dvd_of_pow_eq_one hx
    have dy := orderOf_dvd_of_pow_eq_one hy
    obtain ⟨i,hi,xi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
    obtain ⟨j,hj,yj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dy
    apply Nat.dvd_antisymm
    · rw [yj]
      apply orderOf_dvd_of_pow_eq_one
      exact (h j hj).mpr (yj ▸ pow_orderOf_eq_one y)
    · rw [xi]
      apply orderOf_dvd_of_pow_eq_one
      exact (h i hi).mp (xi ▸ pow_orderOf_eq_one x)
  · intro h j _
    simp only [← orderOf_dvd_iff_pow_eq_one,h]

/-- A complete characterization of a miss on actual elements, on any
covered schedule of prime-power blocks. -/
theorem miss_iff {G H : Type*} [Group G] [Group H] (x : G) (y : H)
    (u s a b : ℕ) (steps : List ℕ)
    (hcop : a.Coprime b) (hsteps : ∀ z ∈ steps, Stage.primePower z)
    (hcover : a ∣ steps.prod ∨ b ∣ steps.prod)
    (hx : orderOf (x^(u*2^s)) ∣ a) (hy : orderOf (y^(u*2^s)) ∣ b) :
    ¬wins x y u s steps ↔
      x^(u*2^s)=1 ∧ y^(u*2^s)=1 ∧ orderOf (x^u)=orderOf (y^u) := by
  classical
  unfold wins
  rw [Stage.covered_group_checkpoints _ _ hcop hx hy steps hsteps hcover]
  constructor
  · intro miss
    have ends : x^(u*2^s)=1 ∧ y^(u*2^s)=1 := by tauto
    refine ⟨ends.1, ends.2, ?_⟩
    apply (equal_records (x^u) (y^u) s (by simpa [← pow_mul] using ends.1)
      (by simpa [← pow_mul] using ends.2)).mp
    intro j hj
    have atj : ¬Stage.separates ((x^u)^(2^j)=1) ((y^u)^(2^j)=1) :=
      fun h => miss (Or.inl ⟨j,hj,h⟩)
    unfold Stage.separates at atj
    tauto
  · rintro ⟨hxend,hyend,heq⟩ (⟨j,_,hsep⟩ | hn)
    · unfold Stage.separates at hsep
      simp only [← orderOf_dvd_iff_pow_eq_one, heq] at hsep
      tauto
    · exact hn ⟨hxend,hyend⟩


/-- The local order-divisibility assumptions follow from the sizes of the
actual power images. Those sizes and their coprimality for the public exponent
are given by `Antiprimes.Residual.public_power_structure`. -/
theorem miss_iff_of_image_sizes {G H : Type*} [CommGroup G] [CommGroup H]
    (x : G) (y : H) (u s a b : ℕ) (steps : List ℕ)
    (hG : Nat.card (powMonoidHom (u*2^s) : G →* G).range = a)
    (hH : Nat.card (powMonoidHom (u*2^s) : H →* H).range = b)
    (hcop : a.Coprime b) (hsteps : ∀ z ∈ steps, Stage.primePower z)
    (hcover : a ∣ steps.prod ∨ b ∣ steps.prod) :
    ¬wins x y u s steps ↔
      x^(u*2^s)=1 ∧ y^(u*2^s)=1 ∧ orderOf (x^u)=orderOf (y^u) := by
  apply miss_iff x y u s a b steps hcop hsteps hcover
  · rw [← hG]
    exact Subgroup.orderOf_dvd_natCard _ ⟨x,rfl⟩
  · rw [← hH]
    exact Subgroup.orderOf_dvd_natCard _ ⟨y,rfl⟩

end Antiprime.Chain
