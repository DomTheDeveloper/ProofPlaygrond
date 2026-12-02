import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact ATLAS assignment moments and supplied-parameter recurrences

Byline: Dom the Developer.

Source: `round_vi/moments/theorems.txt`, December 2, 2026, sections 1--4.
Assignments retain multiplicity; coprimality is unnecessary for these identities.
Evaluating with supplied `s = p + q` does not construct `s` from `N = p*q`.
-/
namespace Research.AtlasRecurrences

section Semiring
variable {R : Type*} [CommSemiring R]

/-- Assign each component to one of two coordinate products. -/
def assignments : List R → List (R × R)
  | [] => [(1, 1)]
  | u :: us =>
      (assignments us).map (fun z => (u * z.1, z.2)) ++
      (assignments us).map (fun z => (z.1, u * z.2))

theorem assignment_count (us : List R) :
    (assignments us).length = 2 ^ us.length := by
  induction us with
  | nil => simp [assignments]
  | cons u us ih => simp [assignments, ih, pow_succ, Nat.mul_two]

theorem assignment_product (us : List R) (z : R × R)
    (hz : z ∈ assignments us) : z.1 * z.2 = us.prod := by
  induction us generalizing z with
  | nil =>
      simp only [assignments, List.mem_singleton] at hz
      subst z
      simp
  | cons u us ih =>
      simp only [assignments, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · simpa [mul_assoc] using congrArg (u * ·) (ih w hw)
      · simpa [mul_assoc, mul_left_comm] using congrArg (u * ·) (ih w hw)

def mixedMoment (us : List R) (i j : ℕ) : R :=
  ((assignments us).map (fun z => z.1 ^ i * z.2 ^ j)).sum

private theorem sum_map_scaled (zs : List (R × R)) (u : R) (i j : ℕ) :
    (zs.map (fun z => (u * z.1) ^ i * z.2 ^ j)).sum =
      u ^ i * (zs.map (fun z => z.1 ^ i * z.2 ^ j)).sum := by
  simp only [mul_pow, mul_assoc]
  exact List.sum_map_mul_left zs (fun z => z.1 ^ i * z.2 ^ j) (u ^ i)

theorem mixedMoment_cons (u : R) (us : List R) (i j : ℕ) :
    mixedMoment (u :: us) i j = (u ^ i + u ^ j) * mixedMoment us i j := by
  simp only [mixedMoment, assignments, List.map_append, List.map_map,
    Function.comp_def, List.sum_append]
  rw [sum_map_scaled]
  have h : ((assignments us).map (fun z => z.1 ^ i * (u * z.2) ^ j)).sum =
      u ^ j * ((assignments us).map (fun z => z.1 ^ i * z.2 ^ j)).sum := by
    simpa [mul_pow, mul_assoc, mul_left_comm] using
      (List.sum_map_mul_left (assignments us) (fun z => z.1 ^ i * z.2 ^ j) (u ^ j))
  rw [h, add_mul]

theorem all_mixed_moments (us : List R) (i j : ℕ) :
    mixedMoment us i j = (us.map (fun u => u ^ i + u ^ j)).prod := by
  induction us with
  | nil => simp [mixedMoment, assignments]
  | cons u us ih => simp [mixedMoment_cons, ih]

theorem diagonal_moment (us : List R) (k : ℕ) :
    mixedMoment us k k = (2 : R) ^ us.length * us.prod ^ k := by
  induction us with
  | nil => simp [mixedMoment, assignments]
  | cons u us ih =>
      simp only [mixedMoment_cons, ih, List.length_cons, List.prod_cons, pow_succ, mul_pow]
      ring

def Z (us : List R) (k : ℕ) : R := (us.map (fun u => 1 + u ^ k)).prod

theorem left_moment (us : List R) (k : ℕ) : mixedMoment us k 0 = Z us k := by
  simp only [all_mixed_moments, pow_zero, Z, add_comm]

theorem right_moment (us : List R) (k : ℕ) : mixedMoment us 0 k = Z us k := by
  simp [all_mixed_moments, Z]

def atlasSum (us : List R) (f : R × R → R) : R := ((assignments us).map f).sum

private theorem atlasSum_add (us : List R) (f g : R × R → R) :
    atlasSum us (fun z => f z + g z) = atlasSum us f + atlasSum us g := by
  unfold atlasSum
  induction assignments us with
  | nil => simp
  | cons z zs ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

private theorem atlasSum_scale (us : List R) (c : R) (f : R × R → R) :
    atlasSum us (fun z => c * f z) = c * atlasSum us f := by
  exact List.sum_map_mul_left (assignments us) f c

theorem first_moment (us : List R) (p q : R) :
    atlasSum us (fun z => q * z.1 + p * z.2) = Z us 1 * (p + q) := by
  rw [atlasSum_add, atlasSum_scale, atlasSum_scale]
  have hleft : atlasSum us (fun z => z.1) = Z us 1 := by
    simpa [atlasSum, mixedMoment] using left_moment us 1
  have hright : atlasSum us (fun z => z.2) = Z us 1 := by
    simpa [atlasSum, mixedMoment] using right_moment us 1
  rw [hleft, hright]
  ring

theorem second_moment (us : List R) (p q : R) :
    atlasSum us (fun z => (q * z.1 + p * z.2) ^ 2) =
      Z us 2 * (p ^ 2 + q ^ 2) + 2 * p * q * mixedMoment us 1 1 := by
  have hexpand : (fun z : R × R => (q * z.1 + p * z.2) ^ 2) =
      (fun z => (q ^ 2 * z.1 ^ 2 + p ^ 2 * z.2 ^ 2) +
        2 * p * q * (z.1 * z.2)) := by
    funext z
    ring
  rw [hexpand, atlasSum_add, atlasSum_add, atlasSum_scale,
    atlasSum_scale, atlasSum_scale]
  have hleft : atlasSum us (fun z => z.1 ^ 2) = Z us 2 := by
    simpa [atlasSum, mixedMoment] using left_moment us 2
  have hright : atlasSum us (fun z => z.2 ^ 2) = Z us 2 := by
    simpa [atlasSum, mixedMoment] using right_moment us 2
  rw [hleft, hright]
  simp only [mixedMoment, atlasSum, pow_one]
  ring

structure Monomial (R : Type*) where
  coefficient : R
  leftDegree : ℕ
  rightDegree : ℕ

def polynomialValue (terms : List (Monomial R)) (z : R × R) : R :=
  (terms.map (fun t => t.coefficient * (z.1 ^ t.leftDegree * z.2 ^ t.rightDegree))).sum

/-- All supplied finite polynomials aggregate through the mixed-moment product.
Coefficient acquisition and exponentiation costs remain separate. -/
theorem polynomial_aggregation (us : List R) (terms : List (Monomial R)) :
    atlasSum us (polynomialValue terms) =
      (terms.map (fun t => t.coefficient *
        (us.map (fun u => u ^ t.leftDegree + u ^ t.rightDegree)).prod)).sum := by
  induction terms with
  | nil =>
      change ((assignments us).map (fun _ => (0 : R))).sum = 0
      induction assignments us with
      | nil => rfl
      | cons z zs ih => simp
  | cons t terms ih =>
      have he : polynomialValue (t :: terms) =
          (fun z => t.coefficient * (z.1 ^ t.leftDegree * z.2 ^ t.rightDegree) +
            polynomialValue terms z) := by
        funext z
        simp [polynomialValue]
      rw [he, atlasSum_add, atlasSum_scale, ih]
      simp only [List.map_cons, List.sum_cons]
      change t.coefficient * mixedMoment us t.leftDegree t.rightDegree + _ = _
      rw [all_mixed_moments]

end Semiring

section Ring
variable {R : Type*} [CommRing R]

theorem second_moment_sum_product (us : List R) (p q : R) :
    atlasSum us (fun z => (q * z.1 + p * z.2) ^ 2) =
      Z us 2 * (p + q) ^ 2 +
        2 * p * q * ((2 : R) ^ us.length * us.prod - Z us 2) := by
  rw [second_moment, diagonal_moment]
  simp only [pow_one]
  ring

def powerState (s N : R) : ℕ → R × R
  | 0 => (2, s)
  | n + 1 => let z := powerState s N n; (z.2, s * z.2 - N * z.1)

def powerSum (s N : R) (n : ℕ) : R := (powerState s N n).1

theorem powerState_correct (p q : R) (n : ℕ) :
    powerState (p + q) (p * q) n =
      (p ^ n + q ^ n, p ^ (n + 1) + q ^ (n + 1)) := by
  induction n with
  | zero => simp [powerState]; ring
  | succ n ih =>
      simp only [powerState, ih]
      apply Prod.ext
      · rfl
      · simp only [pow_succ]; ring

theorem powerSum_correct (p q : R) (n : ℕ) :
    powerSum (p + q) (p * q) n = p ^ n + q ^ n := by
  simp [powerSum, powerState_correct]

theorem powerSum_zero (s N : R) : powerSum s N 0 = 2 := rfl

theorem powerSum_one (s N : R) : powerSum s N 1 = s := rfl

theorem powerSum_recurrence (s N : R) (n : ℕ) :
    powerSum s N (n + 2) = s * powerSum s N (n + 1) - N * powerSum s N n := rfl

/-- Two multiplications and one subtraction per update; a unit-operation model,
excluding input, output, memory, and the bit cost of ring operations. -/
def powerStateWithCost (s N : R) : ℕ → (R × R) × ℕ
  | 0 => ((2, s), 0)
  | n + 1 =>
      let z := powerStateWithCost s N n
      ((z.1.2, s * z.1.2 - N * z.1.1), z.2 + 3)

theorem powerStateWithCost_spec (s N : R) (n : ℕ) :
    powerStateWithCost s N n = (powerState s N n, 3 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powerStateWithCost, powerState, ih, Nat.mul_add]

end Ring

section IntegralDomain
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Identifiability with a nonzero coefficient, not an N-only evaluator. -/
theorem first_moment_identifies_sum (us : List R) (hz : Z us 1 ≠ 0)
    (p q p' q' : R) :
    atlasSum us (fun z => q * z.1 + p * z.2) =
      atlasSum us (fun z => q' * z.1 + p' * z.2) ↔ p + q = p' + q' := by
  rw [first_moment, first_moment]
  exact mul_right_inj' hz

end IntegralDomain

def recurrenceWork : ℕ → ℕ
  | 0 => 0
  | n + 1 => recurrenceWork n + 3

theorem recurrence_work_exact (n : ℕ) : recurrenceWork n = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [recurrenceWork, ih, Nat.mul_add]

/-- Nodes in full binary assignment expansion, not bit operations. -/
def enumerationNodes : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * enumerationNodes n + 1

theorem enumeration_nodes_exact (n : ℕ) : enumerationNodes n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        enumerationNodes (n + 1) + 1 = 2 * (enumerationNodes n + 1) := by
          simp [enumerationNodes]; omega
        _ = 2 * 2 ^ (n + 1) := by rw [ih]
        _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; omega

end Research.AtlasRecurrences
