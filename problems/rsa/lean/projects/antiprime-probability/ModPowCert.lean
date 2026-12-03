import Init.Data.Nat.PowMod
import Mathlib.Data.Nat.GCD.Basic

/-! Kernel-checkable forms of the two Pocklington witness tests. Lean's `Nat.powMod`
uses binary exponentiation and reduces modulo the modulus after each multiplication. -/

namespace Antiprime.ModPowCert

/-- Certify an ordinary natural-number modular power by checking reduced powers. -/
theorem pow_residue (a e m r : ℕ) (h : Nat.powMod a e m = r) : a ^ e % m = r :=
  (Nat.powMod_def a e m).symm.trans h

/-- Certify the coprimality half of a Pocklington witness in the same manner. -/
theorem shifted_coprime (a n p : ℕ)
    (h : (Nat.powMod a ((n-1)/p) n + n - 1).Coprime n) :
    (a ^ ((n-1)/p) % n + n - 1).Coprime n := by
  simpa only [Nat.powMod_def] using h

end Antiprime.ModPowCert
