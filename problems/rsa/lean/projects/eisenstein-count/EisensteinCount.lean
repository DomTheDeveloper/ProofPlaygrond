import Lean.Elab.Tactic.Omega

namespace EisensteinCount

private theorem remThree (x : Nat) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
  omega

private theorem remTwo (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 := by
  omega

private theorem powerModThree (p e : Nat) :
    p^e % 3 = if e = 0 then 1 else if p % 3 = 0 then 0
      else if p % 3 = 1 then 1 else if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have nextParity : (e+1) % 2 = (if e % 2 = 0 then 1 else 0) := by
      split <;> omega
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    rcases remThree p with hp | hp | hp <;> rcases remTwo e with he | he <;>
      by_cases hz : e = 0 <;> simp_all [nextParity, Nat.succ_eq_add_one]

theorem primePowerCriterion (p e : Nat) :
    (p^e + 1) % 3 = 0 ↔ p % 3 = 2 ∧ e % 2 = 1 := by
  rw [Nat.add_mod, powerModThree]
  rcases remThree p with hp | hp | hp <;> rcases remTwo e with he | he <;>
    by_cases hz : e = 0 <;> simp_all

private theorem threeDividesProduct (x y : Nat) :
    (x*y) % 3 = 0 ↔ x % 3 = 0 ∨ y % 3 = 0 := by
  rw [Nat.mul_mod]
  rcases remThree x with hx | hx | hx <;> rcases remThree y with hy | hy | hy <;>
    simp [hx, hy]

def countAtOne : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e) :: rest => (p^e + 1) * countAtOne rest

/-- Applied to the full prime-power factorization, this is the modulus-three
    criterion for the count. The identity itself works for every list. -/
theorem countCriterion (powers : List (Nat × Nat)) :
    countAtOne powers % 3 = 0 ↔
      ∃ entry ∈ powers, entry.1 % 3 = 2 ∧ entry.2 % 2 = 1 := by
  induction powers with
  | nil => simp [countAtOne]
  | cons head rest ih =>
    obtain ⟨p,e⟩ := head
    rw [countAtOne, threeDividesProduct, primePowerCriterion, ih]
    simp

def norm (x y : Nat) : Nat := x*x + x*y + y*y

/-- Two norm representations and their determinant certify this proper split. -/
theorem twoRepresentations :
    norm 4044 317 = 17736373 ∧ norm 3892 579 = 17736373 ∧
    Nat.gcd 17736373 (4044*579-3892*317) = 4327 ∧
    4099*4327 = 17736373 ∧ 1 < 4327 ∧ 4327 < 17736373 := by decide

#print axioms countCriterion
#print axioms twoRepresentations

end EisensteinCount

