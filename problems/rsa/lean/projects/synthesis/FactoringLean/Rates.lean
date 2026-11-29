import Solution
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bit lengths, rather than input values, index all running times below. -/
namespace FactoringLean

/-- A single polynomial bounds the cost for every input length. -/
def PolyBound (T : ℕ → ℕ) : Prop := ∃ A d : ℕ, ∀ n, T n ≤ A * (n + 1) ^ d

/-- Uniform polynomial control of the constants in the family of fixed-root rates. -/
def UniformRootBound (T : ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ k ≥ 1, ∀ n, T n ≤ (A * k ^ d) * 2 ^ (n / k)

private theorem block_bound (n k : ℕ) (hk : 0 < k) : n + 1 ≤ k * (n / k + 1) := by
  have hm := Nat.mod_lt n hk
  have he := Nat.mod_add_div n k
  rw [Nat.mul_add_one]
  omega

private theorem polynomial_absorption (t d : ℕ) : (t + 1) ^ d ≤ (d + 1) ^ d * 2 ^ t := by
  let m := t / (d + 1)
  have hblock := block_bound t (d + 1) (by omega)
  have he : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hmd : m * d ≤ t := by
    have := Nat.div_mul_le_self t (d + 1)
    change t / (d + 1) * d ≤ t
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ d)) this
  calc
    (t + 1) ^ d ≤ ((d + 1) * (m + 1)) ^ d := Nat.pow_le_pow_left hblock d
    _ ≤ ((d + 1) * (2 ^ m)) ^ d := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) d
    _ = (d + 1) ^ d * 2 ^ (m * d) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmd)

/-- The full fixed-root family yields P exactly when its constants admit uniform polynomial growth. -/
theorem polynomial_iff_uniform_roots (T : ℕ → ℕ) : PolyBound T ↔ UniformRootBound T := by
  constructor
  · rintro ⟨A, d, h⟩
    refine ⟨A * (d + 1) ^ d, d, ?_⟩
    intro k hk n
    calc
      T n ≤ A * (n + 1) ^ d := h n
      _ ≤ A * (k * (n / k + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (block_bound n k hk) d)
      _ = (A * k ^ d) * (n / k + 1) ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ (A * k ^ d) * ((d + 1) ^ d * 2 ^ (n / k)) :=
        Nat.mul_le_mul_left _ (polynomial_absorption _ _)
      _ = _ := by ring
  · rintro ⟨A, d, h⟩
    refine ⟨A, d, fun n => ?_⟩
    simpa [Nat.div_eq_of_lt (Nat.lt_succ_self n)] using h (n + 1) (by omega) n

/-- The two definitions apply to the same finite-alphabet factoring machine and binary encoding. -/
theorem tm_polynomial_iff_uniform_roots :
    (∃ M : Factoring.FactoringMachine, M.FiniteAlphabets ∧ PolyBound M.time) ↔
    (∃ M : Factoring.FactoringMachine, M.FiniteAlphabets ∧ UniformRootBound M.time) := by
  simp only [polynomial_iff_uniform_roots]

/-- Upstream kernel-checked all-fixed-roots theorem, in the same notation. -/
theorem existing_rate : ∃ M : Factoring.FactoringMachine, M.FiniteAlphabets ∧
    ∀ k ≥ 1, ∃ C : ℕ, ∀ n, M.time n ≤ C * 2 ^ (n / k) := by
  obtain ⟨M, h⟩ := Factoring.subexponentialRate
  obtain ⟨_, hM, _⟩ := h 1 (by decide)
  exact ⟨M, hM, fun k hk => by obtain ⟨C, _, hC⟩ := h k hk; exact ⟨C, hC⟩⟩

/-- The square-root-exponential example has exactly this minimal fixed-root constant at k=4m. -/
theorem sqrt_envelope_exact (m : ℕ) (hm : 0 < m) (C : ℕ) :
    (∀ n, 2 ^ n.sqrt ≤ C * 2 ^ (n / (4 * m))) ↔ 2 ^ m ≤ C := by
  constructor
  · intro h
    specialize h ((2 * m) * (2 * m))
    rw [Nat.sqrt_eq] at h
    have he : (2 * m) * (2 * m) = m * (4 * m) := by ring
    rw [he, Nat.mul_div_cancel _ (by omega), show 2 * m = m + m by omega, pow_add] at h
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  · intro hC n
    let s := n.sqrt
    have hs : s * s ≤ n := Nat.sqrt_le _
    have hk : 0 < 4 * m := by omega
    have hsq : s * (4 * m) ≤ n + m * (4 * m) := by
      have := sq_nonneg ((s : ℤ) - 2 * m)
      zify at hs ⊢
      nlinarith
    have hd := Nat.div_le_div_right (c := 4 * m) hsq
    rw [Nat.mul_div_cancel _ hk, Nat.add_mul_div_right _ _ hk] at hd
    calc
      2 ^ n.sqrt ≤ 2 ^ (n / (4 * m) + m) := Nat.pow_le_pow_right (by decide) hd
      _ = 2 ^ m * 2 ^ (n / (4 * m)) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hC

namespace Engine
open Factoring.Aux

/-- Exact bit length at which the upstream schedule first admits a recursive grouping level. -/
def firstThreshold : ℕ := (9 * 48 ^ 16) ^ 40

theorem depth_zero_iff (n : ℕ) : ellOf n = 0 ↔ n < firstThreshold := by
  have h1 : Kb K0u 1 ^ 40 = firstThreshold := by rw [show (1 : ℕ) = 0 + 1 by rfl, Kb_succ]; rfl
  constructor
  · intro he
    simpa [he, h1] using lt_Kb_ellOf n
  · intro hn
    by_contra h
    have he : 1 ≤ ellOf n := by omega
    have hle := Nat.pow_le_pow_left (Kb48_mono he) 40
    have hn' := Kb_ellOf_le he
    omega

theorem no_grouping_at_2048 : ellOf 2048 = 0 :=
  (depth_zero_iff _).2 (by decide)

/-- Unconditional lower bound on the size parameter in this particular cost certificate. -/
theorem certificate_floor {V n : ℕ} (h : UniReq V n) :
    n < 9 ^ 40 * (Nat.log 2 V) ^ 80 := by
  let K := Kb K0u (ellOf n)
  have hl : (K + 2) ^ (3 * K ^ 8 + 50) ≤ V := h.lv
  have h2 : 2 ^ (K ^ 8) ≤ V := calc
    2 ^ (K ^ 8) ≤ (K + 2) ^ (K ^ 8) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (K + 2) ^ (3 * K ^ 8 + 50) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ V := hl
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2
  have hn : n < (9 * K ^ 16) ^ 40 := by simpa only [Kb_succ] using lt_Kb_ellOf n
  calc
    n < (9 * K ^ 16) ^ 40 := hn
    _ = 9 ^ 40 * (K ^ 8) ^ 80 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 80)

/-- Every admissible certificate value eventually exceeds each polynomial in the bit length.
This statement concerns the proof's resource parameter, not the machine's elapsed steps. -/
theorem certificate_exceeds_polynomials (A d : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ V, UniReq V n → A * (n + 1) ^ d < V := by
  let j := A + 680 * d + 2
  refine ⟨Kb K0u j ^ 40, ?_⟩
  intro n hn V hV
  let K := Kb K0u (ellOf n)
  have hj := le_ellOf hn
  have hbig : j < K := lt_of_le_of_lt hj (lt_Kb48 _)
  have hnine : 9 ≤ K + 2 := by have := Kb48_ge48 (ellOf n); dsimp [K]; omega
  have hK : 1 < K + 2 := by omega
  have hn' : n < (9 * K ^ 16) ^ 40 := by simpa only [Kb_succ] using lt_Kb_ellOf n
  have hnK : n + 1 ≤ (K + 2) ^ 680 := calc
    n + 1 ≤ (9 * K ^ 16) ^ 40 := hn'
    _ ≤ ((K + 2) * (K + 2) ^ 16) ^ 40 := Nat.pow_le_pow_left (Nat.mul_le_mul hnine
      (Nat.pow_le_pow_left (by omega) _)) _
    _ = (K + 2) ^ 680 := by rw [← pow_succ', ← pow_mul]
  have hA : A ≤ K + 2 := by dsimp [j] at hbig; omega
  have hp : 680 * d + 1 < 3 * K ^ 8 + 50 := by
    have := Nat.le_self_pow (by decide : 8 ≠ 0) K
    dsimp [j] at hbig
    omega
  calc
    A * (n + 1) ^ d ≤ (K + 2) * ((K + 2) ^ 680) ^ d :=
      Nat.mul_le_mul hA (Nat.pow_le_pow_left hnK d)
    _ = (K + 2) ^ (680 * d + 1) := by rw [← pow_mul, pow_succ']
    _ < (K + 2) ^ (3 * K ^ 8 + 50) := Nat.pow_lt_pow_right hK hp
    _ ≤ V := hV.lv

end Engine
end FactoringLean
