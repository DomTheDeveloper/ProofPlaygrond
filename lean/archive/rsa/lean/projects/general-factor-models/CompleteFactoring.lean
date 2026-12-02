import PrimeSeparation
import LucasProbes
import HarveyReference

/-! The full Lean entry point first refines by residues computed from the original
input. Every resulting block goes through validated quadratic or linear-form splits.
The proven factorization fallback also handles a missed split or a prime terminal. -/
namespace CompleteFactoring

def mixedProbe (n : Nat) : Option Nat :=
  match LucasProbes.split n with
  | some d => some d.val
  | none => HarveyReference.scalarCover n

def finish (x : Nat) : List Nat := HarveyReference.checked mixedProbe (x.log2+1) x

private theorem finish_correct (n : Nat) (hn : n ≠ 0) :
    (finish n).prod = n ∧ ∀ p ∈ finish n, Nat.Prime p :=
  HarveyReference.checked_correct _ _ _ hn

def factor (n : Nat) : List Nat :=
  (PrimeSeparation.refine (n.log2+1) (PrimeSeparation.orderResidues n) n).flatMap finish

private theorem product_finished (xs : List Nat) (hx : xs.prod ≠ 0) :
    (xs.flatMap finish).prod = xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, Nat.mul_ne_zero_iff] at hx
    simp [(finish_correct x hx.1).1, ih hx.2]

theorem factor_correct (n : Nat) (hn : n ≠ 0) :
    (factor n).prod = n ∧ ∀ p ∈ factor n, Nat.Prime p := by
  let blocks := PrimeSeparation.refine (n.log2+1) (PrimeSeparation.orderResidues n) n
  have prodN : blocks.prod = n := PrimeSeparation.refine_product _ _ _
  constructor
  · exact (product_finished blocks (by rw [prodN]; exact hn)).trans prodN
  · intro p h
    change p ∈ blocks.flatMap finish at h
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp h
    have nonzero : x ≠ 0 := by
      intro eq
      have dv : x ∣ n := by rw [← prodN]; exact List.dvd_prod hx
      rw [eq] at dv
      exact hn (by simpa using dv)
    exact (finish_correct x nonzero).2 p hp

#eval (factor 600851475143).mergeSort
#print axioms factor_correct
end CompleteFactoring
