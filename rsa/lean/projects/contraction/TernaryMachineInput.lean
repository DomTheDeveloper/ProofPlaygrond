module

public import TernaryPrefix
public import FactoringAux.MulCount
public import FactoringAux.Level

@[expose] public section

namespace Factoring.Three

open Factoring.Aux

/-- Instantiate the field-valued search oracle by the value of the pinned multiplication network. -/
theorem fromMultiplication {p q W s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hW : p*q < 2^W) (hs : p*q < 2^(pL s * pL s)) :
    search (fun k x => countFromThree (p*q) k x (mulNet s F (p*q) k x).value) W
      = (p*q).minFac := by
  apply semiprimeSearch hp hq hW
  intro k x
  exact mulNet_value s (p*q) k x (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)) hs

#print axioms fromMultiplication

/-- In F3 the inverse of the true rectangle multiplier 2^m is 2^m itself. -/
theorem realChoices {g L : ℕ} (T : GridClique F g L) :
    gridZ T = (2:F)^(tB L * (rects g).card) * ∑ ι : Choice g L, Zι T ι := by
  have hu : (2:F)*2 = 1 := by decide +kernel
  rw [← sum_Zι, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]

#print axioms realChoices

end Factoring.Three
