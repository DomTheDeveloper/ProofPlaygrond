module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace CarryRecurrence
open Finset

/-- Predictions already determined by the observations are identical for all fits. -/
theorem forced_prediction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] K) (seen : Set V) (agree : ∀ v ∈ seen, f v = g v)
    {v : V} (hv : v ∈ Submodule.span K seen) : f v = g v := by
  have incl : Submodule.span K seen ≤ LinearMap.ker (f-g) := by
    apply Submodule.span_le.mpr
    intro x hx
    change f x - g x = 0
    exact sub_eq_zero.mpr (agree x hx)
  exact sub_eq_zero.mp (show f v - g v = 0 from incl hv)

/-- Each independent clean feature consumes a dimension of the ambient vector space. -/
theorem independent_budget {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] {v : ι → V} (h : LinearIndependent K v) :
    Fintype.card ι ≤ Module.finrank K V := h.fintype_card_le_finrank

/-- A finite search with at most b genuine K-way choices on each surviving path. -/
inductive Search (K : ℕ) : ℕ → Type
  | stop (b : ℕ) : Search K b
  | reject (b : ℕ) : Search K b
  | forced {b : ℕ} : Search K b → Search K b
  | fork {b : ℕ} : (Fin K → Search K b) → Search K (b+1)

def Search.leaves {K b : ℕ} : Search K b → ℕ
  | .stop _ => 1
  | .reject _ => 0
  | .forced t => t.leaves
  | .fork f => ∑ i, (f i).leaves

theorem leaf_bound {K b : ℕ} (hk : 0<K) (t : Search K b) : t.leaves ≤ K^b := by
  induction t with
  | stop b => exact Nat.one_le_pow b K hk
  | reject b => exact Nat.zero_le _
  | forced t ih => exact ih
  | @fork b f ih =>
    change (∑ i : Fin K, (f i).leaves) ≤ _
    calc
      _ ≤ ∑ _i : Fin K, K^b := Finset.sum_le_sum (fun i _ => ih i)
      _ = _ := by simp [pow_succ,Nat.mul_comm]

/-- A linear dependence of features with an inconsistent target forces an exception. -/
theorem dependence_forces_error {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset I) (w : I → K) (x : I → V) (y : I → K) (f : V →ₗ[K] K)
    (hx : ∑ i ∈ s, w i • x i = 0) (hy : ∑ i ∈ s, w i * y i ≠ 0) :
    ∃ i ∈ s, f (x i) ≠ y i := by
  by_contra! h
  apply hy
  calc
    _ = ∑ i ∈ s, w i * f (x i) := Finset.sum_congr rfl (fun i hi => by rw [h i hi])
    _ = f (∑ i ∈ s, w i • x i) := by simp
    _ = 0 := by rw [hx,map_zero]

/-- A disjoint set of inconsistent tests certifies a lower bound on all predictors. -/
theorem disjoint_error_bound {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]
    (sets : I → Finset T) (bad : T → Prop) [DecidablePred bad]
    (apart : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hits : ∀ i, ∃ t ∈ sets i, bad t) :
    Fintype.card I ≤ Fintype.card {t : T // bad t} := by
  classical
  choose t mem err using hits
  apply Fintype.card_le_of_injective (fun i => (⟨t i,err i⟩ : {t : T // bad t}))
  intro i j eq
  by_contra h
  have he : t i = t j := congrArg Subtype.val eq
  exact Finset.disjoint_left.mp (apart i j h) (mem i) (he ▸ mem j)

/-- The explicit list search for possible outgoing carries, parameterized by its choices. -/
def enumerate {Y : Type*} (choices : List Y → List Y) : ℕ → List Y → List (List Y)
  | 0, _ => [[]]
  | n+1, history => (choices history).flatMap fun y =>
      (enumerate choices n (history ++ [y])).map (fun tail => y :: tail)

def permitted {Y : Type*} (choices : List Y → List Y) : List Y → List Y → Prop
  | _, [] => True
  | history, y :: rest => y ∈ choices history ∧ permitted choices (history ++ [y]) rest

/-- A candidate is returned exactly when every step is admitted on its own preceding history. -/
theorem enumerate_exact {Y : Type*} (choices : List Y → List Y) (w history : List Y) :
    w ∈ enumerate choices w.length history ↔ permitted choices history w := by
  induction w generalizing history with
  | nil => simp [enumerate,permitted]
  | cons y ys ih =>
    change y :: ys ∈ (choices history).flatMap _ ↔ _ ∧ _
    constructor
    · intro h
      obtain ⟨z,hz,hmem⟩ := List.mem_flatMap.mp h
      obtain ⟨tail,ht,he⟩ := List.mem_map.mp hmem
      cases he
      exact ⟨hz,(ih _).mp ht⟩
    · rintro ⟨hy,ht⟩
      exact List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨ys,(ih _).mpr ht,rfl⟩⟩

/-- Each retained history has at least the threshold mass; all retained mass is at most one. -/
theorem mass_width {I : Type*} (s : Finset I) (w : I → ℚ) (threshold : ℚ)
    (heavy : ∀ i ∈ s, threshold ≤ w i) (total : ∑ i ∈ s, w i ≤ 1) :
    (s.card : ℚ) * threshold ≤ 1 := by
  calc
    _ = ∑ _i ∈ s, threshold := by simp
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum heavy
    _ ≤ 1 := total

end CarryRecurrence
