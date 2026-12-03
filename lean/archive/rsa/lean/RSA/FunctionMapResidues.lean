import Std

/-! Finite residue observations in Sawtooth Search V. The output describes
    all locally possible sums for unit residues with the given product. -/
namespace RSA.FunctionMap

/-- A product r can come from two units whose sum has residue s modulo 24. -/
def locallyPossible (r s : Fin 24) : Prop :=
  ∃ a b : Fin 24, a.val.gcd 24 = 1 ∧ b.val.gcd 24 = 1 ∧
    a*b = r ∧ a+b = s

instance (r s : Fin 24) : Decidable (locallyPossible r s) := by
  unfold locallyPossible
  infer_instance

theorem unitSquare24 : ∀ a : Fin 24, a.val.gcd 24 = 1 → a*a = 1 := by decide

private theorem allSumResidues : ∀ r s : Fin 24, r.val.gcd 24 = 1 →
    (locallyPossible r s ↔ s.val.gcd 24 = (r.val+1).gcd 24) := by
  decide

/-- Complete characterization of the locally possible residues. -/
theorem sumResidues24 (r s : Fin 24) (hr : r.val.gcd 24 = 1) :
    locallyPossible r s ↔ s.val.gcd 24 = (r.val+1).gcd 24 :=
  allSumResidues r s hr

/-- The signed gap in the residue ring also gives a public gcd. -/
theorem gapGcd24 : ∀ a b : Fin 24, a.val.gcd 24 = 1 → b.val.gcd 24 = 1 →
    (a-b).val.gcd 24 = (a*b-1).val.gcd 24 := by decide

private theorem unitSums : ∀ a b : Fin 24, a.val.gcd 24 = 1 → b.val.gcd 24 = 1 →
    ((a+b).val).gcd 24 = ((a*b).val+1).gcd 24 := by decide

/-- The ordinary gcd of the sum can be evaluated from the product alone. -/
theorem publicSumGcd24 (p q : Nat) (hp : (p%24).gcd 24 = 1) (hq : (q%24).gcd 24 = 1) :
    (p+q).gcd 24 = (p*q+1).gcd 24 := by
  let a : Fin 24 := ⟨p%24, Nat.mod_lt _ (by decide)⟩
  let b : Fin 24 := ⟨q%24, Nat.mod_lt _ (by decide)⟩
  have h := unitSums a b hp hq
  change ((p%24 + q%24)%24).gcd 24 = ((p%24*(q%24))%24+1).gcd 24 at h
  rw [← Nat.add_mod, ← Nat.mul_mod] at h
  have reduce (n : Nat) : (n%24).gcd 24 = n.gcd 24 := by
    rw [Nat.gcd_comm n 24, Nat.gcd_rec 24 n]
  have hs : ((p*q)%24+1)%24 = (p*q+1)%24 := by
    exact (Nat.add_mod (p*q) 1 24).symm
  calc
    (p+q).gcd 24 = ((p+q)%24).gcd 24 := (reduce _).symm
    _ = ((p*q)%24+1).gcd 24 := h
    _ = (((p*q)%24+1)%24).gcd 24 := (reduce _).symm
    _ = (p*q+1).gcd 24 := by rw [hs, reduce]

end RSA.FunctionMap
