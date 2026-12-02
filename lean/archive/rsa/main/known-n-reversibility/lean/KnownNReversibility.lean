import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq

/-!
# Knowing N: verified reversible algebra and dyadic coefficient core

Public byline: Dom the Developer.

This file proves exact identities, the coefficient valuation underlying the
written orbit argument, factor-gap identities, operand residue coverage,
narrow-window congruence certificates, and finite boundary-list completeness.
It does not assert a formalized modular orbit classification,
a formalized bit-complexity bound, or an efficient factor selector.
-/

namespace KnownNReversibility

/-! ## Quotient-controlled XOR erasure -/

def quotientMask (N k v : ℕ) : ℕ := (N / v) % 2 ^ k

def eraseOperand (N k : ℕ) (uv : ℕ × ℕ) : ℕ × ℕ :=
  (uv.1 ^^^ quotientMask N k uv.2, uv.2)

theorem eraseOperand_involutive (N k : ℕ) :
    Function.Involutive (eraseOperand N k) := by
  rintro ⟨u, v⟩
  simp [eraseOperand, Nat.xor_assoc]

theorem quotientMask_product (p q k : ℕ) (hq : 0 < q) (hp : p < 2 ^ k) :
    quotientMask (p * q) k q = p := by
  simp [quotientMask, Nat.mul_div_cancel p hq, Nat.mod_eq_of_lt hp]

theorem eraseOperand_product (p q k : ℕ) (hq : 0 < q) (hp : p < 2 ^ k) :
    eraseOperand (p * q) k (p, q) = (0, q) := by
  simp [eraseOperand, quotientMask_product p q k hq hp]

theorem recoverOperand_product (p q k : ℕ) (hq : 0 < q) (hp : p < 2 ^ k) :
    eraseOperand (p * q) k (0, q) = (p, q) := by
  simp [eraseOperand, quotientMask_product p q k hq hp]

/-! ## Algebra valid for units and arbitrary commutative rings -/

section Group

variable {G : Type*} [CommGroup G]

def partner (N x : G) : G := N * x⁻¹

theorem partner_involutive (N : G) : Function.Involutive (partner N) := by
  intro x
  simp [partner]

end Group

section Ring

variable {R : Type*} [CommRing R]

def orbitPolynomial (N x : R) : R := N + 1 - (x - 1) ^ 2

theorem orbitPolynomial_expansion (N x : R) :
    orbitPolynomial N x = N + 2 * x - x ^ 2 := by
  unfold orbitPolynomial
  ring

/-- The factor orbit signature is controlled by the factor gap. -/
theorem factor_gap_signature (p q : R) :
    orbitPolynomial (p * q) p = p * (2 - (p - q)) ∧
    orbitPolynomial (p * q) q = q * (2 + (p - q)) := by
  constructor <;> unfold orbitPolynomial <;> ring

/-- The square discriminant used to validate a proposed factor gap. -/
theorem factor_gap_discriminant (p q : R) :
    (p - q) ^ 2 + 4 * (p * q) = (p + q) ^ 2 := by
  ring

/-- The claimed inverse of the translated partner, with explicit unit witnesses. -/
theorem translated_partner_inverse_witness
    (N nInv x xInv : R) (hN : N * nInv = 1) (hx : x * xInv = 1) :
    (2 + N * xInv - 2) * (x * nInv) = 1 ∧ N * (x * nInv) = x := by
  constructor
  · calc
      (2 + N * xInv - 2) * (x * nInv) = (N * nInv) * (x * xInv) := by ring
      _ = 1 := by rw [hN, hx]; simp
  · calc
      N * (x * nInv) = x * (N * nInv) := by ring
      _ = x := by rw [hN]; simp

/-- The invariant identity with denominators cleared; no field assumption is used. -/
theorem orbitPolynomial_transform
    (N x xInv : R) (hx : x * xInv = 1) :
    orbitPolynomial N (2 + N * xInv) * x ^ 2 = -N * orbitPolynomial N x := by
  have htx : (2 + N * xInv) * x - x = x + N := by
    calc
      (2 + N * xInv) * x - x = x + N * (x * xInv) := by ring
      _ = x + N := by rw [hx]; simp
  calc
    orbitPolynomial N (2 + N * xInv) * x ^ 2 =
        (N + 1) * x ^ 2 - ((2 + N * xInv) * x - x) ^ 2 := by
          unfold orbitPolynomial
          ring
    _ = (N + 1) * x ^ 2 - (x + N) ^ 2 := by rw [htx]
    _ = -N * orbitPolynomial N x := by unfold orbitPolynomial; ring

/-- Numerator of displacement for a matrix a I + b B. -/
theorem displacement_numerator (N a b x : R) :
    ((a + 2 * b) * x + b * N) - x * (a + b * x) =
      b * orbitPolynomial N x := by
  unfold orbitPolynomial
  ring

end Ring

/-! ## Exact matrix squaring, proved without matrix-library assumptions -/

abbrev Matrix2 (R : Type*) := (R × R) × (R × R)

def matMul {R : Type*} [Semiring R] (X Y : Matrix2 R) : Matrix2 R :=
  ((X.1.1 * Y.1.1 + X.1.2 * Y.2.1, X.1.1 * Y.1.2 + X.1.2 * Y.2.2),
   (X.2.1 * Y.1.1 + X.2.2 * Y.2.1, X.2.1 * Y.1.2 + X.2.2 * Y.2.2))

def matOne {R : Type*} [Semiring R] : Matrix2 R := ((1, 0), (0, 1))

def matPow {R : Type*} [Semiring R] (X : Matrix2 R) : ℕ → Matrix2 R
  | 0 => matOne
  | n + 1 => matMul X (matPow X n)

def conjugateForm {R : Type*} [Semiring R] (A a b : R) : Matrix2 R :=
  ((a, A * b), (b, a))

theorem matMul_assoc {R : Type*} [CommSemiring R] (X Y Z : Matrix2 R) :
    matMul (matMul X Y) Z = matMul X (matMul Y Z) := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [matMul] <;> ring

theorem matMul_one {R : Type*} [Semiring R] (X : Matrix2 R) :
    matMul X matOne = X := by
  rcases X with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [matMul, matOne]

theorem one_matMul {R : Type*} [Semiring R] (X : Matrix2 R) :
    matMul matOne X = X := by
  rcases X with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [matMul, matOne]

theorem matPow_add {R : Type*} [CommSemiring R] (X : Matrix2 R) (m n : ℕ) :
    matPow X (m + n) = matMul (matPow X m) (matPow X n) := by
  induction m with
  | zero => simp [matPow, one_matMul]
  | succ m ih =>
      simp only [Nat.succ_add, matPow, ih, matMul_assoc]

theorem conjugateForm_square {R : Type*} [CommSemiring R] (A a b : R) :
    matMul (conjugateForm A a b) (conjugateForm A a b) =
      conjugateForm A (a ^ 2 + A * b ^ 2) (2 * a * b) := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [matMul, conjugateForm] <;> ring

/-- The coefficients of C^(2^j), where C = [[1,A],[1,1]]. -/
def dyadicCoefficients (A : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 =>
      let ab := dyadicCoefficients A j
      (ab.1 ^ 2 + A * ab.2 ^ 2, 2 * ab.1 * ab.2)

theorem dyadicCoefficients_matrix (A j : ℕ) :
    matPow (conjugateForm A 1 1) (2 ^ j) =
      conjugateForm A (dyadicCoefficients A j).1 (dyadicCoefficients A j).2 := by
  induction j with
  | zero => simp [dyadicCoefficients, matPow, matMul_one]
  | succ j ih =>
      have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
      rw [he, matPow_add, ih, conjugateForm_square]
      rfl

/-- The odd coefficient and exact odd part of the doubling coefficient. -/
theorem dyadicCoefficients_odd_part (A j : ℕ) (hA : Even A) :
    Odd (dyadicCoefficients A j).1 ∧
      ∃ w, Odd w ∧ (dyadicCoefficients A j).2 = 2 ^ j * w := by
  induction j with
  | zero => simp [dyadicCoefficients]
  | succ j ih =>
      rcases ih with ⟨ha, w, hw, hb⟩
      constructor
      · exact ha.pow.add_even (hA.mul_right ((dyadicCoefficients A j).2 ^ 2))
      · refine ⟨(dyadicCoefficients A j).1 * w, ha.mul hw, ?_⟩
        change 2 * (dyadicCoefficients A j).1 * (dyadicCoefficients A j).2 = _
        rw [hb, pow_succ]
        ring

theorem dyadicCoefficients_power_dvd (A j : ℕ) (hA : Even A) :
    2 ^ j ∣ (dyadicCoefficients A j).2 := by
  rcases (dyadicCoefficients_odd_part A j hA).2 with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

/-- Exact valuation core: the next power of two never divides the coefficient. -/
theorem dyadicCoefficients_next_power_not_dvd (A j : ℕ) (hA : Even A) :
    ¬ 2 ^ (j + 1) ∣ (dyadicCoefficients A j).2 := by
  rcases (dyadicCoefficients_odd_part A j hA).2 with ⟨w, hw, hb⟩
  intro h
  rw [hb, pow_succ] at h
  have hpos : 0 < (2 : ℕ) ^ j := Nat.two_pow_pos j
  exact hw.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left hpos h)

/-! ## Public seed coverage at the residue level -/

def publicSeed (N : ℕ) : ℕ := if N % 8 = 7 then 3 else 1

def targetModulus (N : ℕ) : ℕ := if N % 4 = 1 then 2 else 4

/-- Pure residue coverage, stronger than the prime-only special case. -/
theorem publicSeed_operand_residue (p q : ℕ) (hp : Odd p) (hq : Odd q) :
    p % targetModulus (p * q) = publicSeed (p * q) % targetModulus (p * q) ∨
    q % targetModulus (p * q) = publicSeed (p * q) % targetModulus (p * q) := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have hp4 : p % 4 = (p % 8) % 4 := by omega
  have hq4 : q % 4 = (q % 8) % 4 := by omega
  rcases hp8 with hp8 | hp8 | hp8 | hp8 <;>
    rcases hq8 with hq8 | hq8 | hq8 | hq8 <;>
    simp [publicSeed, targetModulus, Nat.mul_mod, hp4, hq4, hp8, hq8, hp2, hq2]

/-! ## Narrow-window congruence certificates -/

/-- An interval shorter than a modulus contains at most one representative
of each residue class. The interval need not begin at zero. -/
theorem narrow_window_congruence_unique (a b L U m : ℕ)
    (haL : L ≤ a) (haU : a ≤ U) (hbL : L ≤ b) (hbU : b ≤ U)
    (hwidth : U - L < m) (hresidue : a % m = b % m) : a = b := by
  have hcong : Nat.ModEq m a b := hresidue
  apply hcong.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

/-- Low product residues together with a narrow product interval force the
exact product, once a candidate box and its bounds have been supplied. -/
theorem narrow_product_window_forces_product (N q p L U A B m : ℕ)
    (hqL : L ≤ q) (hqU : q ≤ U) (hpA : A ≤ p) (hpB : p ≤ B)
    (hNL : L * A ≤ N) (hNU : N ≤ U * B)
    (hwidth : U * B - L * A < m) (hresidue : (q * p) % m = N % m) :
    q * p = N := by
  exact narrow_window_congruence_unique (q * p) N (L * A) (U * B) m
    (Nat.mul_le_mul hqL hpA) (Nat.mul_le_mul hqU hpB) hNL hNU hwidth hresidue

/-! ## Complete recovery from an explicitly supplied boundary list -/

def boundaryCandidates {α β γ : Type*} (reverse : β × γ → α)
    (known : β) (boundaries : List γ) : List α :=
  boundaries.map (fun g => reverse (known, g))

theorem boundaryCandidates_complete {α β γ : Type*}
    (forward : α → β × γ) (reverse : β × γ → α)
    (hinverse : Function.LeftInverse reverse forward)
    (target : α) (known : β) (garbage : γ) (boundaries : List γ)
    (hforward : forward target = (known, garbage)) (hmem : garbage ∈ boundaries) :
    target ∈ boundaryCandidates reverse known boundaries := by
  apply List.mem_map.mpr
  refine ⟨garbage, hmem, ?_⟩
  rw [← hforward]
  exact hinverse target

theorem boundaryCandidates_length {α β γ : Type*}
    (reverse : β × γ → α) (known : β) (boundaries : List γ) :
    (boundaryCandidates reverse known boundaries).length = boundaries.length := by
  simp [boundaryCandidates]

theorem verified_boundaryCandidates_complete {α β γ : Type*}
    (forward : α → β × γ) (reverse : β × γ → α)
    (hinverse : Function.LeftInverse reverse forward)
    (target : α) (known : β) (garbage : γ) (boundaries : List γ)
    (hforward : forward target = (known, garbage)) (hmem : garbage ∈ boundaries)
    (valid : α → Bool) (hvalid : valid target = true) :
    target ∈ (boundaryCandidates reverse known boundaries).filter valid := by
  simp only [List.mem_filter]
  exact ⟨boundaryCandidates_complete forward reverse hinverse target known garbage
    boundaries hforward hmem, hvalid⟩

end KnownNReversibility
