import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Basic

/-!
# Exact constant floors from the prime-pair atlas

Author: Dom the Developer

Source: `problems/rsa/papers/constant-floors/paper.tex` (30 November 2026).
These arithmetic theorems require positive balanced integers, not primality.
The rational certificate bound states its endpoint and interior hypotheses
explicitly. The prime-ratio density argument is not asserted here.
-/

namespace Research.ConstantFloors

theorem quotient_eq_of_band {a d k : Nat} (hd : 0 < d)
    (hl : k * d ≤ a) (hu : a < (k + 1) * d) : a / d = k := by
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hd).2 hu
    omega
  · exact (Nat.le_div_iff_mul_le hd).2 hl

theorem missing_two (p q : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (hpq : p ≤ 2 * q) : (p ^ 2 + q ^ 2) / (p * q) = 2 := by
  have hpos : 0 < p * q := Nat.mul_pos (by omega) hq
  have hlo : 2 * (p * q) ≤ p ^ 2 + q ^ 2 := by
    exact_mod_cast (by nlinarith [sq_nonneg ((p : Int) - q)] :
      (2 : Int) * ((p : Int) * q) ≤ (p : Int)^2 + (q : Int)^2)
  have hstrip : 0 ≤ ((p : Int) - q) * (2 * q - p) := mul_nonneg (by omega) (by omega)
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hhi : p ^ 2 + q ^ 2 < 3 * (p * q) := by
    have hstripNat : p ^ 2 + 2 * q ^ 2 ≤ 3 * p * q := by
      exact_mod_cast (by nlinarith [hstrip] : (p : Int)^2 + 2*(q:Int)^2 ≤ 3*p*q)
    nlinarith
  exact quotient_eq_of_band hpos hlo hhi

theorem missing_two_remainder (p q : Int) :
    p ^ 2 + q ^ 2 - 2 * (p * q) = (p - q) ^ 2 := by ring

theorem gap_remainder_identity (p q : Int) :
    (p * q - 1) ^ 2 - (p - q) ^ 2 = (p ^ 2 - 1) * (q ^ 2 - 1) := by ring

theorem midpoint_remainder_identity (p q : Int) :
    (p * q + 1) ^ 2 - (p + q) ^ 2 = (p ^ 2 - 1) * (q ^ 2 - 1) := by ring

/-- Two witnesses bound any universal divisor of the remainder differences. -/
theorem universal_modulus_divides_576 (m : Nat)
    (h7 : m ∣ (7^2 - 1) * (5^2 - 1))
    (h13 : m ∣ (13^2 - 1) * (11^2 - 1)) : m ∣ 576 := by
  have h := Nat.dvd_gcd h7 h13
  norm_num at h
  exact h

theorem top_witness_band (p q : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (hpq : p ≤ 2 * q) :
    32 * (66 ^ 2 * (p * q)) ≤ (157 * p + 222 * q) ^ 2 ∧
    (157 * p + 222 * q) ^ 2 < 33 * (66 ^ 2 * (p * q)) := by
  have hpos : 0 < p * q := Nat.mul_pos (by omega) hq
  have hposZ : 0 < (p : Int) * q := by exact_mod_cast hpos
  have hstrip : 0 ≤ ((p : Int) - q) * (2 * q - p) := mul_nonneg (by omega) (by omega)
  have htail : 0 ≤ (q : Int) * (2 * q - p) := mul_nonneg (by omega) (by omega)
  have hlower := sq_nonneg ((157 : Int) * p - 222 * q)
  constructor
  · exact_mod_cast (by nlinarith : (32 : Int) * (66^2 * ((p:Int)*q)) ≤ (157*p+222*q)^2)
  · exact_mod_cast (by nlinarith : (157*(p:Int)+222*q)^2 < 33 * (66^2 * ((p:Int)*q)))

theorem floor_32 (p q : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (hpq : p ≤ 2 * q) :
    (157 * p + 222 * q) ^ 2 / (66 ^ 2 * (p * q)) = 32 := by
  have hd : 0 < 66 ^ 2 * (p * q) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hq)
  exact quotient_eq_of_band hd (top_witness_band p q hq hqp hpq).1
    (top_witness_band p q hq hqp hpq).2

/-- A common rational-square template used by the paper's constructive spectrum. -/
theorem template_band (p q : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (hpq : p ≤ 2 * q) :
    55440 * (p * q) ≤ (99*p + 140*q)^2 ∧
    (99*p + 140*q)^2 ≤ 57122 * (p*q) := by
  have hstrip : 0 ≤ ((p : Int) - q) * (2*q-p) := mul_nonneg (by omega) (by omega)
  have htail : 0 ≤ (q : Int) * (2*q-p) := mul_nonneg (by omega) (by omega)
  constructor
  · exact_mod_cast (by nlinarith [sq_nonneg ((99 : Int)*p-140*q)] :
      (55440 : Int)*((p : Int)*q) ≤ (99*p+140*q)^2)
  · exact_mod_cast (by nlinarith :
      (99*(p : Int)+140*q)^2 ≤ 57122*((p : Int)*q))

theorem scaled_template_floor (p q t d k : Nat)
    (hq : 0 < q) (hqp : q ≤ p) (hpq : p ≤ 2*q) (hd : 0 < d)
    (lower : k*d^2 ≤ 55440*t^2) (upper : 57122*t^2 < (k+1)*d^2) :
    (t^2 * (99*p+140*q)^2) / (d^2*(p*q)) = k := by
  have hN : 0 < p*q := Nat.mul_pos (by omega) hq
  have hden : 0 < d^2*(p*q) := Nat.mul_pos (Nat.pow_pos hd) hN
  obtain ⟨baseLower, baseUpper⟩ := template_band p q hq hqp hpq
  apply quotient_eq_of_band hden
  · calc
      k*(d^2*(p*q)) = (k*d^2)*(p*q) := by ring
      _ ≤ (55440*t^2)*(p*q) := Nat.mul_le_mul_right _ lower
      _ = t^2*(55440*(p*q)) := by ring
      _ ≤ t^2*(99*p+140*q)^2 := Nat.mul_le_mul_left _ baseLower
  · calc
      t^2*(99*p+140*q)^2 ≤ t^2*(57122*(p*q)) := Nat.mul_le_mul_left _ baseUpper
      _ = (57122*t^2)*(p*q) := by ring
      _ < ((k+1)*d^2)*(p*q) := Nat.mul_lt_mul_of_pos_right upper hN
      _ = (k+1)*(d^2*(p*q)) := by ring

/-- Exact rational scales t/d; the index is the desired constant floor. -/
def spectrumWitnesses : List (Nat × Nat) :=
  [(0,1), (3,512), (7,1024), (1,128), (9,1024), (5,512),
   (11,1024), (3,256), (25,2048), (27,2048), (7,512), (29,2048),
   (61,4096), (1,64), (33,2048), (17,1024), (35,2048), (9,512),
   (37,2048), (19,1024), (39,2048), (5,256), (41,2048), (167,8192),
   (171,8192), (87,4096), (89,4096), (181,8192), (369,16384),
   (375,16384), (763,32768), (775,32768), (1575,65536)]

def spectrumWitness (k : Nat) : Nat × Nat := spectrumWitnesses[k]?.getD (0,1)

/-- A finite certificate of 33 rational scales, checked by kernel reduction. -/
theorem spectrum_witness_certificates : ∀ k : Fin 33,
    let w := spectrumWitness k.val
    0 < w.2 ∧ k.val*w.2^2 ≤ 55440*w.1^2 ∧
      57122*w.1^2 < (k.val+1)*w.2^2 := by decide

/-- Every integer 0 through 32 has one fixed square working at every input size. -/
theorem every_floor_through_32 (k : Nat) (hk : k ≤ 32) :
    ∃ t d : Nat, 0 < d ∧ ∀ p q : Nat, 0 < q → q ≤ p → p ≤ 2*q →
      (t^2*(99*p+140*q)^2) / (d^2*(p*q)) = k := by
  have cert := spectrum_witness_certificates ⟨k, by omega⟩
  refine ⟨(spectrumWitness k).1, (spectrumWitness k).2, cert.1, ?_⟩
  intro p q hq hqp hpq
  exact scaled_template_floor p q _ _ k hq hqp hpq cert.1 cert.2.1 cert.2.2

/-- The one-pass coefficient summaries of any finite rational square family. -/
def coefficients : List (Rat × Rat) → Rat × Rat × Rat
  | [] => (0, 0, 0)
  | (a, b) :: xs =>
      let c := coefficients xs
      (a*a + c.1, 2*a*b + c.2.1, b*b + c.2.2)

theorem certificate_psd (xs : List (Rat × Rat)) :
    0 ≤ 289 * (coefficients xs).1 - 204 * (coefficients xs).2.1 +
      144 * (coefficients xs).2.2 := by
  induction xs with
  | nil => simp [coefficients]
  | cons x xs ih =>
      rcases x with ⟨a, b⟩
      simp only [coefficients] at *
      nlinarith [sq_nonneg (17*a - 12*b)]

/--
Three-point rational certificate for the upper cutoff 32. The endpoint bounds
and the interior lower bound at r=17/12 are explicit inputs.
-/
theorem certified_spectrum_upper (A B C : Rat) (k : Nat)
    (hpsd : 0 ≤ 289*A - 204*B + 144*C)
    (hleft : A+B+C ≤ (k : Rat)+1)
    (hright : 4*A+2*B+C ≤ 2*((k : Rat)+1))
    (hmiddle : 204*(k : Rat) ≤ 289*A+204*B+144*C) : k ≤ 32 := by
  have hbound : (35 : Rat) * k ≤ 1154 := by linarith
  by_contra h
  have hk : 33 ≤ k := by omega
  have hkRat : (33 : Rat) ≤ k := by exact_mod_cast hk
  linarith

theorem square_family_spectrum_upper (xs : List (Rat × Rat)) (k : Nat)
    (hleft : (coefficients xs).1 + (coefficients xs).2.1 +
      (coefficients xs).2.2 ≤ (k : Rat)+1)
    (hright : 4*(coefficients xs).1 + 2*(coefficients xs).2.1 +
      (coefficients xs).2.2 ≤ 2*((k : Rat)+1))
    (hmiddle : 204*(k : Rat) ≤ 289*(coefficients xs).1 +
      204*(coefficients xs).2.1 + 144*(coefficients xs).2.2) : k ≤ 32 :=
  certified_spectrum_upper _ _ _ k (certificate_psd xs) hleft hright hmiddle

/-- Counts recursive visits, not bit operations on rational coefficients. -/
def coefficientVisits : List (Rat × Rat) → Nat
  | [] => 0
  | _ :: xs => coefficientVisits xs + 1

theorem coefficient_visits_exact (xs : List (Rat × Rat)) :
    coefficientVisits xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [coefficientVisits, ih]

end Research.ConstantFloors
