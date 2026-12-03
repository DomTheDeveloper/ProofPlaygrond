import GeneralSieve
import Mathlib.Computability.Halting

/-! A total pointwise sieve whose universal soundness cannot be recognized
uniformly by any algorithm. Candidates are natural-number stage bounds. -/

namespace Antiprime.SieveComputability

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Antiprime.GeneralSieve

/-- The sieve retains stage t exactly when its bounded program evaluation returns no result. -/
def accepted (c : Code) (x : ℕ) : Set ℕ := {t | evaln t c x = none}

/-- Even treating (stage, program, input) as a single input, each individual check is primitive recursive. -/
theorem bounded_check_primrec :
    PrimrecPred (fun a : (ℕ × Code) × ℕ => a.1.1 ∈ accepted a.1.2 a.2) := by
  exact Primrec.eq.comp primrec_evaln (Primrec.const none)

/-- On a finite initial segment a single simulation at the endpoint certifies every stage. -/
theorem sound_through_iff (c : Code) (x T : ℕ) :
    Sound id (Set.Iic T) (accepted c x) ↔ evaln T c x = none := by
  constructor
  · intro h
    exact h (Set.mem_Iic.mpr (Nat.le_refl T))
  · intro h t ht
    change evaln t c x = none
    cases he : evaln t c x with
    | none => rfl
    | some v =>
      have hv : v ∈ evaln T c x := evaln_mono ht (show v ∈ evaln t c x from he)
      rw [h] at hv
      exact False.elim (Option.not_mem_none _ hv)

/-- All candidates are required witnesses, and the observation is the identity. -/
theorem sound_iff_nonhalting (c : Code) (x : ℕ) :
    Sound id Set.univ (accepted c x) ↔ ¬ (eval c x).Dom := by
  constructor
  · intro h hd
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := evaln_complete.mp hv
    have empty : evaln t c x = none := h (Set.mem_univ t)
    rw [empty] at ht
    exact Option.not_mem_none _ ht
  · intro h t _
    change evaln t c x = none
    cases he : evaln t c x with
    | none => rfl
    | some v =>
      exfalso
      exact h (Part.dom_iff_mem.mpr ⟨v, evaln_sound (show v ∈ evaln t c x from he)⟩)

/-- A rejected stage and its returned value give a finite witness of unsoundness. -/
theorem unsound_iff_finite_witness (c : Code) (x : ℕ) :
    ¬ Sound id Set.univ (accepted c x) ↔ ∃ t v, v ∈ evaln t c x := by
  classical
  rw [sound_iff_nonhalting, not_not, Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, ht⟩ := evaln_complete.mp hv
    exact ⟨t, v, ht⟩
  · rintro ⟨t, v, ht⟩
    exact ⟨v, evaln_sound ht⟩

/-- No enumerator can enumerate exactly the codes of the sound filters, even for fixed x. -/
theorem sound_not_re (x : ℕ) :
    ¬ REPred fun c => Sound id Set.univ (accepted c x) := by
  intro h
  exact ComputablePred.halting_problem_not_re x (h.of_eq (fun c => sound_iff_nonhalting c x))

/-- Therefore a total, uniform soundness decider does not exist for this family. -/
theorem sound_not_computable (x : ℕ) :
    ¬ ComputablePred fun c => Sound id Set.univ (accepted c x) := by
  intro h
  exact sound_not_re x h.to_re

/-- Unsoundness has a finite counterexample, and these codes are recursively enumerable. -/
theorem unsound_re (x : ℕ) : REPred fun c => ¬ Sound id Set.univ (accepted c x) := by
  classical
  apply (ComputablePred.halting_problem_re x).of_eq
  intro c
  rw [sound_iff_nonhalting]
  exact not_not.symm

end Antiprime.SieveComputability
