import Research.ContractionBoundary
import Research.ContractionSlack

/-!
# Small closed computations for the support constructions

Author: Dom the Developer

Kernel-checked `decide` proofs of explicit finite examples check the executable
Lean definitions directly. They complement the separate Python exhaustive
audit; they do not enumerate all partitions inside Lean.
-/

open Finset Research.ContractionCover Research.ContractionConstruction
  Research.ContractionBudget

example : (layer 0 0).card = 1 := by decide
example : (layer 3 0).card = 1 ∧ (layer 3 1).card = 3 ∧
    (layer 3 2).card = 3 ∧ (layer 3 3).card = 1 := by decide
example : (layer 3 4).card = 0 := by decide

example : dimensionProduct 1 ({∅, Finset.univ} : Finset (Finset (Fin 1))) = 4096 := by
  decide
example : 7 * dimensionProduct 1 ({∅, Finset.univ} : Finset (Finset (Fin 1))) =
    64 * 448 := by decide
example : dimensionProduct 3 (layer 3 1) = 809238528 := by decide
example : dimensionProduct 3 (layer 3 2) = 809238528 := by decide
example : dimensionProduct 3 ({∅} : Finset (Finset (Fin 3))) = 89915392 := by decide
example : (∑ w ∈ Finset.range 4, (layer 3 w).card) = 8 := by decide

private def overlapping : Fin 2 → Finset (Finset (Fin 2)) := fun i =>
  if i = 0 then {∅, {0}, {1}} else {{0}, {1}, Finset.univ}

example : disjointSupport overlapping 0 = {∅, {0}, {1}} := by decide
example : disjointSupport overlapping 1 = {Finset.univ} := by decide
example : Finset.univ.biUnion (disjointSupport overlapping) =
    (Finset.univ : Finset (Finset (Fin 2))) := by decide
