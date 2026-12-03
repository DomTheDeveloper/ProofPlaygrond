import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-! # All sound sieves accessible through an observation

A sieve accepts a set of observable labels. The image of the witness set is the
least sound acceptance set, by the image/preimage adjunction. This is an
information theorem; enumerating the witness set can itself be expensive.
-/
namespace Antiprime.GeneralSieve

variable {X Y : Type*}

/-- The observation labels a sound sieve is required to accept. -/
def labels (h : X → Y) (W : Set X) : Set Y := h '' W

/-- A rule is sound when it retains every witness. -/
def Sound (h : X → Y) (W : Set X) (A : Set Y) : Prop := W ⊆ h ⁻¹' A

theorem sound_iff (h : X → Y) (W : Set X) (A : Set Y) :
    Sound h W A ↔ labels h W ⊆ A := by
  exact Set.image_subset_iff.symm

theorem strongest (h : X → Y) (W : Set X) :
    Sound h W (labels h W) ∧ ∀ A, Sound h W A → labels h W ⊆ A :=
  ⟨(sound_iff ..).2 Set.Subset.rfl, fun _ => (sound_iff ..).1⟩

/-- The best observable rule can identify every witness exactly iff witness
membership is constant on the fibers of the observation. -/
theorem exact_iff_fibers (h : X → Y) (W : Set X) :
    (∃ A : Set Y, W = h ⁻¹' A) ↔ ∀ x y, h x = h y → (x ∈ W ↔ y ∈ W) := by
  constructor
  · rintro ⟨A, rfl⟩ x y hxy
    change h x ∈ A ↔ h y ∈ A
    rw [hxy]
  · intro hf
    refine ⟨labels h W, Set.Subset.antisymm (strongest h W).1 ?_⟩
    rintro x ⟨y, hy, hxy⟩
    exact (hf y x hxy).mp hy

/-- Sound rules differ freely exactly on labels that no witness produces. -/
noncomputable def rulesEquiv (h : X → Y) (W : Set X) :
    {A : Set Y // Sound h W A} ≃ Set {y : Y // y ∉ labels h W} where
  toFun A := {y | y.val ∈ A.val}
  invFun B := ⟨{y | y ∈ labels h W ∨ ∃ hy : y ∉ labels h W, (⟨y, hy⟩ : {v // v ∉ labels h W}) ∈ B},
    (sound_iff ..).2 (fun _ hy => Or.inl hy)⟩
  left_inv A := by
    apply Subtype.ext
    ext y
    change (y ∈ labels h W ∨ ∃ _ : y ∉ labels h W, y ∈ A.val) ↔ y ∈ A.val
    constructor
    · rintro (hy | ⟨_,hy⟩)
      · exact (sound_iff h W A.val).1 A.property hy
      · exact hy
    · intro hy
      by_cases hw : y ∈ labels h W
      · exact Or.inl hw
      · exact Or.inr ⟨hw,hy⟩
  right_inv B := by
    ext y
    change (y.val ∈ labels h W ∨ ∃ hy : y.val ∉ labels h W,
      (⟨y.val, hy⟩ : {v // v ∉ labels h W}) ∈ B) ↔ y ∈ B
    simp [y.property]

theorem number_of_sound_rules [Finite Y] (h : X → Y) (W : Set X) :
    Nat.card {A : Set Y // Sound h W A} =
      2 ^ (Nat.card Y - Nat.card (labels h W)) := by
  classical
  let _ := Fintype.ofFinite Y
  rw [Nat.card_congr (rulesEquiv h W)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_subtype_compl]

/-- For computably listed witnesses, image gives an explicit finite synthesis. -/
theorem finite_synthesis [DecidableEq Y] (h : X → Y) (W : Finset X) :
    (↑(W.image h) : Set Y) = labels h (↑W : Set X) := by
  ext y
  simp [labels]

/-- Enumerate exactly the sound label masks when witnesses and all labels are finite.
Each mask extends the required bits by a subset of the complementary bits. -/
def allRules [Fintype Y] [DecidableEq Y] (h : X → Y) (W : Finset X) : Finset (Finset Y) :=
  let required := W.image h
  (Finset.univ \ required).powerset.image (fun extra => required ∪ extra)

theorem mem_allRules [Fintype Y] [DecidableEq Y] (h : X → Y) (W : Finset X) (A : Finset Y) :
    A ∈ allRules h W ↔ Sound h (↑W : Set X) (↑A : Set Y) := by
  rw [sound_iff, ← finite_synthesis]
  change A ∈ allRules h W ↔ W.image h ⊆ A
  constructor
  · intro hA
    obtain ⟨extra, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.subset_union_left
  · intro hw
    apply Finset.mem_image.mpr
    refine ⟨A \ W.image h, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro y hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩
    · ext y
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hh | ⟨hA, _⟩)
        · exact hw hh
        · exact hA
      · intro hA
        by_cases hh : y ∈ W.image h
        · exact Or.inl hh
        · exact Or.inr ⟨hA,hh⟩

variable {I : Type*} {V : I → Type*}

/-- Joint observations keep the dependence between measured coordinates. -/
def joint (f : (i : I) → X → V i) (x : X) : (i : I) → V i := fun i => f i x

theorem joint_sound (f : (i : I) → X → V i) (W : Set X)
    (rules : (i : I) → Set (V i)) (hs : ∀ i, Sound (f i) W (rules i)) :
    Sound (joint f) W {v | ∀ i, v i ∈ rules i} := fun _ hw i => hs i hw

/-- Separate optimal tests match the joint optimal test precisely when every tuple
of individually attained measurements can be produced by a single common witness. -/
theorem joint_exact_iff (f : (i : I) → X → V i) (W : Set X) :
    labels (joint f) W = {v | ∀ i, v i ∈ labels (f i) W} ↔
    ∀ v : (i : I) → V i, (∀ i, ∃ x ∈ W, f i x = v i) → ∃ x ∈ W, ∀ i, f i x = v i := by
  constructor
  · intro he v hv
    have hj : v ∈ labels (joint f) W := he.symm ▸ hv
    obtain ⟨x, hx, h⟩ := hj
    exact ⟨x, hx, fun i => congrFun h i⟩
  · intro h
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      exact ⟨x,hx,rfl⟩
    · intro hv
      obtain ⟨x,hx,hv'⟩ := h v hv
      exact ⟨x,hx,funext hv'⟩

/-- Restrict a bit vector to the coordinates in S. -/
def restrictBits (S : Set I) (x : I → Bool) : S → Bool := fun i => x i.val

/-- The witnesses are all bit vectors except the all-false vector. -/
def hasTrue (I : Type*) : Set (I → Bool) := {x | ∃ i, x i = true}

/-- Every incomplete projection is filled by witnesses. -/
theorem incomplete_projection_full (S : Set I) (hmiss : ∃ j, j ∉ S) :
    labels (restrictBits S) (hasTrue I) = Set.univ := by
  classical
  obtain ⟨j,hj⟩ := hmiss
  apply Set.eq_univ_of_forall
  intro y
  let x (i : I) := if hi : i ∈ S then y ⟨i,hi⟩ else true
  refine ⟨x, ⟨j, by simp [x,hj]⟩, ?_⟩
  funext i
  simp [restrictBits,x,i.property]

/-- Every sound sieve using a proper coordinate subset accepts the all-false
nonwitness. The conclusion holds simultaneously for all such subsets and rules. -/
theorem all_incomplete_rules_miss_zero :
    (fun _ : I => false) ∉ hasTrue I ∧
    ∀ (S : Set I), (∃ j, j ∉ S) → ∀ (A : Set (S → Bool)),
      Sound (restrictBits S) (hasTrue I) A → restrictBits S (fun _ => false) ∈ A := by
  refine ⟨by simp [hasTrue], ?_⟩
  intro S hS A hs
  apply (sound_iff _ _ _).mp hs
  rw [incomplete_projection_full S hS]
  trivial

end Antiprime.GeneralSieve
