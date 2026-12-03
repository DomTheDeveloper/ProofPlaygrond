import RectangleSieve
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Algebraic certificate for fast multipoint evaluation over a composite modulus. -/
namespace Antiprime.RectangleSieve
open Polynomial

/-- One polynomial generates every column of the additive rectangle. -/
noncomputable def polynomial (n : ℕ) (A : List ℕ) : Polynomial (ZMod n) :=
  (A.map (fun a => X + C (a : ZMod n))).prod

theorem eval_polynomial (n : ℕ) (A : List ℕ) (b : ℕ) :
    (polynomial n A).eval (b : ZMod n) = ((column A b).prod : ZMod n) := by
  induction A with
  | nil => simp [polynomial,column]
  | cons a A ih =>
    change ((X+C (a : ZMod n)) * polynomial n A).eval (b : ZMod n) =
      (((a+b)*(column A b).prod : ℕ) : ZMod n)
    rw [eval_mul,eval_add,eval_X,eval_C,ih,Nat.cast_mul,Nat.cast_add,add_comm (b : ZMod n) a]

/-- Any exact multipoint evaluation table, in canonical residues, is a valid
input to the rectangle gcd search. This holds for every positive composite modulus. -/
theorem recover_from_evaluations {n : ℕ} (hn : 1<n) (A B : List ℕ)
    (evals : ℕ → ZMod n)
    (htable : ∀ b ∈ B, evals b = (polynomial n A).eval (b : ZMod n))
    (hrange : ∀ a ∈ A, ∀ b ∈ B, 0<a+b ∧ a+b<n)
    (hit : ∃ a ∈ A, ∃ b ∈ B, 1 < n.gcd (a+b)) :
    ∃ d, findWith n A B (fun b => (evals b).val) = some d ∧ d ∣ n ∧ 1<d ∧ d<n := by
  apply findWith_complete hn A B _ _ hrange hit
  intro b hb
  rw [htable b hb,eval_polynomial,ZMod.val_natCast]

/-- Covering an entire interval by exact sums needs at least as many cells as
integers covered. This counts cells and does not lower-bound factoring. -/
theorem exact_interval_capacity {A B : Finset ℕ} {W : ℕ}
    (cover : ∀ z ∈ Finset.Icc 1 W, ∃ a ∈ A, ∃ b ∈ B, a+b=z) :
    W ≤ A.card * B.card := by
  let grid := A.product B
  let values := grid.image (fun t => t.1+t.2)
  have inc : Finset.Icc 1 W ⊆ values := by
    intro z hz
    obtain ⟨a,ha,b,hb,heq⟩ := cover z hz
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,heq⟩
  have h := (Finset.card_le_card inc).trans (Finset.card_image_le (s := grid) (f := fun t => t.1+t.2))
  simpa [grid,Nat.card_Icc] using h

end Antiprime.RectangleSieve
