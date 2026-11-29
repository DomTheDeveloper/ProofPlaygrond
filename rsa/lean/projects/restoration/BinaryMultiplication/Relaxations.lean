module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Relaxations

/-- A signed three-literal clause accepts if at least one variable matches its sign. -/
def clause (signs assignment : Fin 3 → Bool) : Prop := ∃ i, assignment i = signs i

theorem all_eight_clauses_unsatisfiable :
    ¬ ∃ a : Fin 3 → Bool, ∀ s : Fin 3 → Bool, clause s a := by
  rintro ⟨a,h⟩
  obtain ⟨i,hi⟩ := h (fun j => !(a j))
  cases hb : a i <;> simp [hb] at hi

def signedValue (sign : Bool) (v : ℚ) : ℚ := if sign then v else 1-v

theorem all_eight_relaxations_feasible :
    ∃ x : Fin 3 → ℚ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ s : Fin 3 → Bool, 1 ≤ ∑ i, signedValue (s i) (x i) := by
  refine ⟨fun _ => 1/2,fun _ => by norm_num, fun s => ?_⟩
  have h (b : Bool) : signedValue b (1/2) = 1/2 := by cases b <;> norm_num [signedValue]
  simp only [h,Fin.sum_univ_three]
  norm_num

private def u (j : ℕ) : ℚ :=
  (([17,6,14,10,17] : List ℚ)[j]?).getD 0 / 17

private def c (j : ℕ) : ℚ :=
  (([0,0,3,0,5,11,0,7,0,0,0] : List ℚ)[j]?).getD 0 / 17

/-- All ten relaxed binary long-multiplication columns accept 17 as a putative
    factor of 437, including the endpoint digits and the carry bounds. -/
theorem fractional_factor_counterexample :
    ¬(17 ∣ (437 : ℕ)) ∧
    ∃ bits carry : ℕ → ℚ,
      bits 0=1 ∧ bits 4=1 ∧ carry 0=0 ∧ carry 10=0 ∧
      (∀ j : Fin 5, 0 ≤ bits j ∧ bits j ≤ 1) ∧
      (∀ j : Fin 11, 0 ≤ carry j ∧ carry j ≤ 1) ∧
      (∀ j : Fin 10, (5 ≤ j.val → bits j=0) ∧
        bits j + (if 4 ≤ j.val then bits (j.val-4) else 0) + carry j =
          (((437:ℕ).testBit j.val).toNat : ℚ) + 2*carry (j.val+1)) := by
  refine ⟨by decide,u,c,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro j; fin_cases j <;> norm_num [u,c,Nat.testBit, List.getElem?_cons_succ]) | norm_num [u,c,List.getElem?_cons_succ]

end Relaxations
