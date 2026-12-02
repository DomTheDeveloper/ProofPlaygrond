/-
SPDX-License-Identifier: Apache-2.0

Explicit arithmetic rate witnesses for the external proof at revision
c91cc3f4947caca8977e81a5d14244f73b5ae2b1:
https://github.com/IsaacRudich/SubexponentialDeterministicFactoring

The pointwise inequalities below adapt proof reasoning from
FactoringAux/UniExp.lean, FactoringAux/EngineCostFinal.lean, and
FactoringAux/UniCost.lean, making their existentially packaged thresholds
explicit. The complete upstream Apache-2.0 license is included below.
No external program implementation is reproduced or executed.

This module is checked separately in the pinned external Mathlib project.
It proves arithmetic majorants, not the conjectured square-root-log rate,
measured machine time, or a practical running-time claim.
-/
module

public import FactoringAux.UniMain

@[expose] public section

namespace RSA.ExternalRateAudit

open Factoring.Aux Factoring.Aux.Copied Factoring.Aux.Copied.PLib

/-- The literal threshold used by the upstream proof of `ev_W`. -/
def wThreshold : ℕ := 45451759374148

/-- The explicit witness recovered from `ev_W0` and `exists_ell`. -/
def bottomThreshold (a : ℕ) : ℕ := wThreshold + 552 * (2 * a * 2882 + 1) + 6 * a

/-- The threshold used for all exponents along the finite chain. -/
def chainThreshold (k : ℕ) : ℕ :=
  wThreshold + bottomThreshold (2 * k * 24 ^ (80696 * k)) +
    2 * k * 8017 + 4 * k + 4 * k * 801

/-- The threshold for the top exponent, including both addition splits. -/
def topThreshold (k : ℕ) : ℕ :=
  max (17280 * (2 * k))
    (max (1 + 64 * 3324 ^ 4 * 81 * (4 * k) ^ 4) (801 * (4 * k)))

/-- An explicit modulus for `Zof`; the factors four and two account for sums. -/
def exponentThreshold (k : ℕ) : ℕ :=
  max (max (topThreshold (4 * k)) (chainThreshold (4 * k))) (36000 * (2 * k))

/-- The corresponding input-length cutoff. This is a bound, not an evaluator. -/
def lengthThreshold (k : ℕ) : ℕ := Kb K0u (max (exponentThreshold k) 1) ^ 40

/-- An explicit finite-prefix additive majorant, including every short input. -/
def prefixConstant (k : ℕ) : ℕ := ∑ m ∈ Finset.range (lengthThreshold k), Zu m

/-- The source cost coefficient explicitly chosen in the external proof. -/
def sourceCoefficient : ℕ := 200 * (4 * 4096 ^ 100) ^ 4

/-- The source exponent after the requirements are enlarged. -/
def inflatedExponent (n : ℕ) : ℕ := 16 * Zu n + 127

/-- The explicit additive constant for `inflatedExponent`. -/
def inflatedConstant (k : ℕ) : ℕ := 16 * prefixConstant (16 * k) + 127

/-- The arithmetic source-cost majorant exhibited by the proof. -/
def sourceMajorant (n : ℕ) : ℕ := sourceCoefficient * (2 ^ inflatedExponent n + 1) ^ 2408

/-- Its explicit multiplicative constant at a requested rate. -/
def sourceConstant (k : ℕ) : ℕ :=
  sourceCoefficient * 2 ^ (2408 * (inflatedConstant (2409 * k) + 1))

/-- The final algebraic constant for supplied compilation/simulation constants. -/
def compiledConstant (Q k0 cc k : ℕ) : ℕ :=
  cc * (Q * (24 * k + k0 + 200 * (24 * k + 1) ^ 3 * (sourceConstant (24 * k) + 1) + 1) ^ 2 +
    24 * k + 1) ^ 3

/-- A literal geometric threshold; this removes the existential wrapper of `exists_ell`. -/
theorem geometric_threshold (a : ℕ) :
    a * (552 * (a + 1) + 1) * 23 ^ (552 * (a + 1)) ≤ 24 ^ (552 * (a + 1)) := by
  let j := 24 * (a + 1)
  have hj : j = 24 * (a + 1) := rfl
  have e : 552 * (a + 1) = 23 * j := by rw [hj]; ring
  rw [e]
  have hj1 : 1 ≤ j := by omega
  have h1 : a * (23 * j + 1) ≤ j * j := by
    have e : a * (23 * j + 1) = 23 * (a * j) + a := by ring
    have e2 : j * j = 24 * (a * j) + 24 * j := by rw [hj]; ring
    have : a ≤ a * j := Nat.le_mul_of_pos_right _ hj1
    omega
  have h2 := two_pow_ge_sq j (by omega)
  have h3 := pow_23_24 j
  calc a * (23 * j + 1) * 23 ^ (23 * j) ≤ 2 ^ j * 23 ^ (23 * j) :=
        Nat.mul_le_mul_right _ (le_trans h1 h2)
    _ ≤ 24 ^ (23 * j) := h3

/-- The first top term, with its explicit threshold. -/
theorem first_top_bound (k ℓ n : ℕ) (hX : 17280 * k ≤ ℓ) (h : UGood ℓ n) :
    k * (2160 * (2 ^ sOf n) ^ 4 / Kb K0u ℓ) ≤ n := by
  obtain ⟨-, -, hn1, -, -⟩ := good_facts h
  have hS := S_le_n n
  have hlt := lt_Kb48 ℓ
  show k * (2160 * (2 ^ sOf n) ^ 4 / Kb K0u ℓ) ≤ n
  generalize (2 ^ sOf n) ^ 4 = S4 at hS ⊢
  generalize Kb K0u ℓ = P at hlt ⊢
  refine le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) (Nat.div_le_of_le_mul ?_)
  have e1 : k * (2160 * S4) ≤ k * (2160 * (4 * n + 4)) := Nat.mul_le_mul_left _ (by omega)
  have e2 : 17280 * k * n ≤ P * n := Nat.mul_le_mul_right _ (by omega)
  have e3 : k ≤ k * n := Nat.le_mul_of_pos_right _ hn1
  have e4 : k * (2160 * (4 * n + 4)) = 8640 * (k * n) + 8640 * k := by ring
  have e5 : 17280 * k * n = 17280 * (k * n) := by ring
  omega

/-- The cubic top term, with its explicit threshold. -/
theorem second_top_bound (k ℓ n : ℕ)
    (hX : 1 + 64 * 3324 ^ 4 * 81 * k ^ 4 ≤ ℓ) (h : UGood ℓ n) :
    k * (1662 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3)) ≤ n := by
  obtain ⟨M, hM⟩ : ∃ M, M = 64 * 3324 ^ 4 * 81 * k ^ 4 := ⟨_, rfl⟩
  have hXM : 1 + M ≤ ℓ := by omega
  have hc := ev_poly (1 + M) 32 (by norm_num) hXM h
  have hS := S_le_n n
  have hab := absorb_cube (3324 * k * Gs K0u ℓ) (2 ^ sOf n)
  have hP1 : 1 ≤ Kb K0u ℓ ^ 32 := Nat.one_le_pow _ _ (by have := Kb48_ge48 ℓ; omega)
  have e1 : 3324 * k * Gs K0u ℓ * (4 * (3324 * k * Gs K0u ℓ)) ^ 3 = M * Kb K0u ℓ ^ 32 := by
    rw [hM]; show 3324 * k * (3 * Kb K0u ℓ ^ 8) * (4 * (3324 * k * (3 * Kb K0u ℓ ^ 8))) ^ 3 = _; ring
  have e2 : 2 * (k * (1662 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3))) = 3324 * k * Gs K0u ℓ * (2 ^ sOf n) ^ 3 := by ring
  have e3 : (1 + M) * Kb K0u ℓ ^ 32 = Kb K0u ℓ ^ 32 + M * Kb K0u ℓ ^ 32 := by ring
  show k * (1662 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3)) ≤ n
  omega

/-- A pointwise polynomial estimate underlying the third top threshold. -/
theorem top_polynomial_bound (ℓ n : ℕ) (h : UGood ℓ n) :
    ePolyT (Kb K0u ℓ) (Gs K0u ℓ) (sOf n) n (mbn K0u ℓ n) ≤ 801 * Kb K0u ℓ ^ 10 := by
  have hP := Kb48_ge48 ℓ
  obtain ⟨-, -, -, hA, -⟩ := good_logs h
  unfold ePolyT
  have hg : Gs K0u ℓ + 4 ≤ Kb K0u ℓ ^ 9 := by
    show 3 * Kb K0u ℓ ^ 8 + 4 ≤ _
    have h1 : 1 ≤ Kb K0u ℓ ^ 8 := Nat.one_le_pow _ _ (by omega)
    have h2 : 48 * Kb K0u ℓ ^ 8 ≤ Kb K0u ℓ * Kb K0u ℓ ^ 8 := Nat.mul_le_mul_right _ hP
    have e : Kb K0u ℓ * Kb K0u ℓ ^ 8 = Kb K0u ℓ ^ 9 := by ring
    omega
  calc _ ≤ Kb K0u ℓ ^ 9 * (801 * Kb K0u ℓ) := Nat.mul_le_mul hg hA
    _ = 801 * Kb K0u ℓ ^ 10 := by ring

/-- The level-width estimate at the literal upstream threshold. -/
theorem width_bound (ℓ n : ℕ) (hX : wThreshold ≤ ℓ) (h : UGood ℓ n) :
    Wn K0u ℓ n ≤ 2882 * n := by
  change 45451759374148 ≤ ℓ at hX
  have hev := ev_poly 45451759374148 37 (by norm_num) hX h
  have hP := Kb48_ge48 ℓ
  obtain ⟨-, -, h37, -⟩ := good_bounds h
  have hS := S_le_n n
  have hab := absorb_cube (306 * Gs K0u ℓ) (2 ^ sOf n)
  have hW : Wn K0u ℓ n = 720 * (2 ^ sOf n) ^ 4 + 306 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3) + 2 * ℓ * Gm4 K0u ℓ := rfl
  have e1 : 306 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3) = 306 * Gs K0u ℓ * (2 ^ sOf n) ^ 3 := by ring
  have e2 : 306 * Gs K0u ℓ * (4 * (306 * Gs K0u ℓ)) ^ 3 = 45451759371264 * Kb K0u ℓ ^ 32 := by
    show 306 * (3 * Kb K0u ℓ ^ 8) * (4 * (306 * (3 * Kb K0u ℓ ^ 8))) ^ 3 = _; ring
  have e3 : 2 * ℓ * Gm4 K0u ℓ = 2 * (ℓ * Gm4 K0u ℓ) := by ring
  have p1 : Kb K0u ℓ ^ 32 ≤ Kb K0u ℓ ^ 37 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p0 : 1 ≤ Kb K0u ℓ ^ 37 := Nat.one_le_pow _ _ (by omega)
  have p2 : 45451759371264 * Kb K0u ℓ ^ 32 ≤ 45451759371264 * Kb K0u ℓ ^ 37 := Nat.mul_le_mul_left _ p1
  omega

/-- The bottom-width estimate with a fully specified threshold. -/
theorem bottom_bound (a ℓ n : ℕ) (hX : bottomThreshold a ≤ ℓ) (h : UGood ℓ n) :
    a * W0n K0u ℓ n ≤ n := by
  have hX1 := width_bound
  let j := 552 * (2 * a * 2882 + 1)
  have hj : (2 * a * 2882) * (j + 1) * 23 ^ j ≤ 24 ^ j := geometric_threshold _
  have hX' : wThreshold + j + 6 * a ≤ ℓ := hX
  have hW := hX1 ℓ n (by omega) h
  have hb : 2 * a * 2882 * 23 ^ ℓ ≤ 24 ^ ℓ :=
    pow_dec (le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))) hj) ℓ (by omega)
  have hev := ev_poly (6 * a) 37 (by norm_num) (by omega) h
  have hP := Kb48_ge48 ℓ
  obtain ⟨-, -, h37, -⟩ := good_bounds h
  have hNt : Ntn K0u ℓ n ≤ Wn K0u ℓ n := by unfold Wn; omega
  have hW0 : W0n K0u ℓ n = 23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ + 1 + 2 * ℓ * Gm4 K0u ℓ := rfl
  have m1 : 2 * a * (23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ) ≤ n := by
    refine le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) (Nat.div_le_of_le_mul ?_)
    calc 2 * a * (23 ^ ℓ * Ntn K0u ℓ n) ≤ 2 * a * (23 ^ ℓ * (2882 * n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hNt hW))
      _ = (2 * a * 2882 * 23 ^ ℓ) * n := by ring
      _ ≤ 24 ^ ℓ * n := Nat.mul_le_mul_right _ hb
  have m2 : 2 * a * (1 + 2 * ℓ * Gm4 K0u ℓ) ≤ n := by
    have : 1 + 2 * ℓ * Gm4 K0u ℓ ≤ 3 * Kb K0u ℓ ^ 37 := by
      have : 1 ≤ Kb K0u ℓ ^ 37 := Nat.one_le_pow _ _ (by omega)
      have : 2 * ℓ * Gm4 K0u ℓ = 2 * (ℓ * Gm4 K0u ℓ) := by ring
      omega
    calc _ ≤ 2 * a * (3 * Kb K0u ℓ ^ 37) := Nat.mul_le_mul_left _ this
      _ = 6 * a * Kb K0u ℓ ^ 37 := by ring
      _ ≤ n := hev
  rw [hW0]
  have e : a * (23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ + 1 + 2 * ℓ * Gm4 K0u ℓ) =
      a * (23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ) + a * (1 + 2 * ℓ * Gm4 K0u ℓ) := by ring
  have e2 : 2 * a * (23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ) = 2 * (a * (23 ^ ℓ * Ntn K0u ℓ n / 24 ^ ℓ)) := by ring
  have e3 : 2 * a * (1 + 2 * ℓ * Gm4 K0u ℓ) = 2 * (a * (1 + 2 * ℓ * Gm4 K0u ℓ)) := by ring
  omega

/-- The chain exponent with the explicit exponential-in-`k` threshold. -/
theorem chain_bound (k ℓ n : ℕ) (hk : 1 ≤ k) (hX : chainThreshold k ≤ ℓ) (h : UGood ℓ n) :
    k * zC ℓ n ≤ n := by
  let D := 80696 * k
  have hD : D = 80696 * k := rfl
  have hX1 := width_bound
  have hX2 := bottom_bound (2 * k * 24 ^ D)
  have hX' : wThreshold + bottomThreshold (2 * k * 24 ^ D) +
      2 * k * 8017 + 4 * k + 4 * k * 801 ≤ ℓ := hX
  have hP := Kb48_ge48 ℓ
  obtain ⟨-, h36, -⟩ := good_bounds h
  obtain ⟨-, -, -, -, hA2, hA3, -⟩ := good_logs h
  have hW := hX1 ℓ n (by omega) h
  have hW0 := hX2 ℓ n (by omega) h
  have q1 := ev_poly (2 * k * 8017) 37 (by norm_num) (by omega) h
  have q2 := ev_poly (4 * k) 36 (by norm_num) (by omega) h
  have q3 := ev_poly (4 * k * 801) 1 (by norm_num) (by omega) h
  rw [pow_one] at q3
  have hG4 : Gs K0u ℓ * Gs K0u ℓ * (Gs K0u ℓ * Gs K0u ℓ) = Gm4 K0u ℓ := rfl
  have h24 : 1 ≤ 24 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have hkW0 : 2 * k * W0n K0u ℓ n ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h24)) hW0
  show k * chainMax (mbn K0u ℓ n) K0u ℓ (Ltop (Kb K0u ℓ) (Gs K0u ℓ) (sOf n)) ≤ n
  suffices hc : chainMax (mbn K0u ℓ n) K0u ℓ (Ltop (Kb K0u ℓ) (Gs K0u ℓ) (sOf n)) ≤ n / k by
    exact le_trans (Nat.mul_le_mul_left _ hc) (Nat.mul_div_le n k)
  refine chainMax_le K0u (n / k) (mbn K0u ℓ n) (Wn K0u ℓ n) (W0n K0u ℓ n) (Gs K0u ℓ) (le_refl _) ?_ ?_ ℓ _
    (Kb_le_Gs (K0 := K0u) ℓ (by norm_num)) (chain_hyp1 (K0 := K0u) ℓ (by norm_num) n)
    (chain_hyp2 (K0 := K0u) ℓ (by norm_num) n)
  · intro d N hN hN23
    rw [hG4] at hN ⊢
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    set G4 := Gm4 K0u ℓ
    have hK48 : 48 ≤ Kb K0u d := Kb48_ge48 d
    have hdK : d < Kb K0u d := lt_Kb48 d
    set B := Nat.log 2 (Wn K0u ℓ n + mbn K0u ℓ n + Gs K0u ℓ + Gs K0u ℓ + 64) + 1 with hB
    have hpoly : 2 * k * (7 + (G4 + 9) * B) ≤ n := by
      have t1 : (G4 + 9) * B ≤ 10 * Kb K0u ℓ ^ 36 * (801 * Kb K0u ℓ) := by
        refine Nat.mul_le_mul ?_ hA2
        have : 1 ≤ Kb K0u ℓ ^ 36 := Nat.one_le_pow _ _ (by omega)
        omega
      have t2 : 10 * Kb K0u ℓ ^ 36 * (801 * Kb K0u ℓ) = 8010 * Kb K0u ℓ ^ 37 := by ring
      have t3 : 1 ≤ Kb K0u ℓ ^ 37 := Nat.one_le_pow _ _ (by omega)
      calc 2 * k * (7 + (G4 + 9) * B) ≤ 2 * k * (8017 * Kb K0u ℓ ^ 37) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * k * 8017 * Kb K0u ℓ ^ 37 := by ring
        _ ≤ n := q1
    have hmain : 2 * k * (14 * (N + 2 * G4) / Kb K0u d) ≤ n := by
      by_cases hDK : D ≤ Kb K0u d
      · refine le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) (Nat.div_le_of_le_mul ?_)
        calc 2 * k * (14 * (N + 2 * G4)) ≤ 2 * k * (14 * (2882 * n)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = D * n := by rw [hD]; ring
          _ ≤ Kb K0u d * n := Nat.mul_le_mul_right _ hDK
      · have hd1 : d + 1 ≤ D := by omega
        have hND : N ≤ 24 ^ D * W0n K0u ℓ n := by
          have e : 23 ^ D = 23 ^ (D - (d + 1)) * 23 ^ (d + 1) := by rw [← pow_add]; congr 1; omega
          have e' : 24 ^ D = 24 ^ (D - (d + 1)) * 24 ^ (d + 1) := by rw [← pow_add]; congr 1; omega
          calc N ≤ 23 ^ D * N := Nat.le_mul_of_pos_left _ (by positivity)
            _ = 23 ^ (D - (d + 1)) * (23 ^ (d + 1) * N) := by rw [e, mul_assoc]
            _ ≤ 24 ^ (D - (d + 1)) * (24 ^ (d + 1) * W0n K0u ℓ n) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) hN23
            _ = 24 ^ D * W0n K0u ℓ n := by rw [e', mul_assoc]
        have hdiv : 2 * k * (14 * (N + 2 * G4) / Kb K0u d) ≤ k * (N + 2 * G4) := by
          refine le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) ?_
          refine le_trans (Nat.div_le_div_left hK48 (by norm_num)) ?_
          have : 2 * k * (14 * (N + 2 * G4)) = 28 * (k * (N + 2 * G4)) := by ring
          rw [this]; omega
        have h1 : 2 * (k * N) ≤ n := by
          calc 2 * (k * N) ≤ 2 * (k * (24 ^ D * W0n K0u ℓ n)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hND)
            _ = 2 * k * 24 ^ D * W0n K0u ℓ n := by ring
            _ ≤ n := hW0
        have h2 : 4 * k * G4 ≤ n := le_trans (Nat.mul_le_mul_left _ h36) q2
        have e : k * (N + 2 * G4) = k * N + 2 * (k * G4) := by ring
        have e2 : 4 * k * G4 = 4 * (k * G4) := by ring
        omega
    have e1 : 2 * k * (14 * (N + 2 * G4) / Kb K0u d) = 2 * (k * (14 * (N + 2 * G4) / Kb K0u d)) := by ring
    have e2 : 2 * k * (7 + (G4 + 9) * B) = 2 * (k * (7 + (G4 + 9) * B)) := by ring
    have e3 : (14 * (N + 2 * G4) / Kb K0u d + 7 + (G4 + 9) * B) * k =
        k * (14 * (N + 2 * G4) / Kb K0u d) + k * (7 + (G4 + 9) * B) := by ring
    omega
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have e1 : (W0n K0u ℓ n + 2 * (Nat.log 2 (mbn K0u ℓ n + K0u + 64) + 1)) * k =
        k * W0n K0u ℓ n + 2 * (k * (Nat.log 2 (mbn K0u ℓ n + K0u + 64) + 1)) := by ring
    have e2 : 2 * k * W0n K0u ℓ n = 2 * (k * W0n K0u ℓ n) := by ring
    have e3 : 4 * (k * (Nat.log 2 (mbn K0u ℓ n + K0u + 64) + 1)) ≤ 4 * k * 801 * Kb K0u ℓ := by
      calc 4 * (k * (Nat.log 2 (mbn K0u ℓ n + K0u + 64) + 1)) ≤ 4 * (k * (801 * Kb K0u ℓ)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA3)
        _ = 4 * k * 801 * Kb K0u ℓ := by ring
    omega

/-- A pointwise polynomial estimate for the remaining exponent. -/
theorem rest_polynomial_bound (ℓ n : ℕ) (h : UGood ℓ n) :
    zP ℓ n ≤ 36000 * Kb K0u ℓ ^ 38 := by
  have hP := Kb48_ge48 ℓ
  obtain ⟨-, -, h37, -⟩ := good_bounds h
  obtain ⟨a1, a2, a3, -, -, -, a7⟩ := good_logs h
  have a4 : Nat.log 2 (Kb K0u ℓ) + 1 ≤ 801 * Kb K0u ℓ :=
    le_trans (Nat.add_le_add_right (Nat.log_mono_right (by omega : Kb K0u ℓ ≤ Kb K0u ℓ + 2)) 1) a7
  unfold zP
  set P := Kb K0u ℓ
  have hpw : ∀ i j, i ≤ j → P ^ i ≤ P ^ j := fun i j hij => Nat.pow_le_pow_right (by omega) hij
  have p1 : P ≤ P ^ 38 := by simpa using hpw 1 38 (by norm_num)
  have t1 : ℓ * Gm4 K0u ℓ * (Nat.log 2 (Wn K0u ℓ n + 1) + 1) ≤ 801 * P ^ 38 :=
    calc _ ≤ P ^ 37 * (801 * P) := Nat.mul_le_mul h37 a2
      _ = 801 * P ^ 38 := by ring
  have t5 : (3 * P ^ 8 + 50) * (Nat.log 2 (P + 2) + 1) ≤ 801 * P ^ 38 := by
    have h1 : 48 ≤ P ^ 8 := le_trans hP (by simpa using hpw 1 8 (by norm_num))
    have h2 : 48 * P ^ 8 ≤ P * P ^ 8 := Nat.mul_le_mul_right _ hP
    have h3 : 3 * P ^ 8 + 50 ≤ P ^ 9 := by
      have e : P * P ^ 8 = P ^ 9 := by ring
      omega
    calc _ ≤ P ^ 9 * (801 * P) := Nat.mul_le_mul h3 a7
      _ = 801 * P ^ 10 := by ring
      _ ≤ 801 * P ^ 38 := Nat.mul_le_mul_left _ (hpw _ _ (by norm_num))
  generalize (3 * P ^ 8 + 50) * (Nat.log 2 (P + 2) + 1) = T5 at t5 ⊢
  omega

/-- Combining two bounds at twice the requested reciprocal rate. -/
theorem weighted_add {k a b n : ℕ} (ha : 2 * k * a ≤ n) (hb : 2 * k * b ≤ n) :
    k * (a + b) ≤ n := by
  have e : 2 * (k * (a + b)) = 2 * k * a + 2 * k * b := by ring
  omega

/-- The top exponent with all threshold choices explicit. -/
theorem top_bound (k ℓ n : ℕ) (hX : topThreshold k ≤ ℓ) (h : UGood ℓ n) :
    k * zT ℓ n ≤ n := by
  have hx1 : 17280 * (2 * k) ≤ ℓ := le_trans (le_max_left _ _) hX
  have hx23 : max (1 + 64 * 3324 ^ 4 * 81 * (4 * k) ^ 4) (801 * (4 * k)) ≤ ℓ :=
    le_trans (le_max_right _ _) hX
  have h1 := first_top_bound (2 * k) ℓ n hx1 h
  have h2 := second_top_bound (4 * k) ℓ n (le_trans (le_max_left _ _) hx23) h
  have h3 := top_polynomial_bound ℓ n h
  have h3p := ev_poly (801 * (4 * k)) 10 (by omega) (le_trans (le_max_right _ _) hx23) h
  have h3' : (4 * k) * ePolyT (Kb K0u ℓ) (Gs K0u ℓ) (sOf n) n (mbn K0u ℓ n) ≤ n := by
    calc _ ≤ (4 * k) * (801 * Kb K0u ℓ ^ 10) := Nat.mul_le_mul_left _ h3
      _ = (801 * (4 * k)) * Kb K0u ℓ ^ 10 := by ring
      _ ≤ n := h3p
  have h2' : 2 * (2 * k) * (1662 * (Gs K0u ℓ * (2 ^ sOf n) ^ 3)) ≤ n := by
    nlinarith only [h2]
  have h3'' : 2 * (2 * k) * ePolyT (Kb K0u ℓ) (Gs K0u ℓ) (sOf n) n (mbn K0u ℓ n) ≤ n := by
    nlinarith only [h3']
  have h23 := weighted_add h2' h3''
  have ht := eTop_split ℓ n (mbn K0u ℓ n)
  exact le_trans (Nat.mul_le_mul_left k ht) (weighted_add h1 h23)

/-- The remaining exponent at its explicit linear threshold. -/
theorem rest_bound (k ℓ n : ℕ) (hX : 36000 * k ≤ ℓ) (h : UGood ℓ n) :
    k * zP ℓ n ≤ n := by
  calc k * zP ℓ n ≤ k * (36000 * Kb K0u ℓ ^ 38) :=
      Nat.mul_le_mul_left _ (rest_polynomial_bound ℓ n h)
    _ = (36000 * k) * Kb K0u ℓ ^ 38 := by ring
    _ ≤ n := ev_poly (36000 * k) 38 (by omega) hX h

/-- A fully specified modulus for the exponent on good pairs. -/
theorem Zof_small_explicit (k ℓ n : ℕ) (hk : 1 ≤ k)
    (hX : exponentThreshold k ≤ ℓ) (h : UGood ℓ n) :
    k * Zof ℓ n ≤ n := by
  have htc : max (topThreshold (4 * k)) (chainThreshold (4 * k)) ≤ ℓ :=
    le_trans (le_max_left _ _) hX
  have ht := top_bound (4 * k) ℓ n (le_trans (le_max_left _ _) htc) h
  have hc := chain_bound (4 * k) ℓ n (by omega) (le_trans (le_max_right _ _) htc) h
  have hp := rest_bound (2 * k) ℓ n (le_trans (le_max_right _ _) hX) h
  have ht' : 2 * (2 * k) * zT ℓ n ≤ n := by nlinarith only [ht]
  have hc' : 2 * (2 * k) * zC ℓ n ≤ n := by nlinarith only [hc]
  exact weighted_add (weighted_add ht' hc') hp

/-- Beyond the explicit length threshold, no additive constant is needed. -/
theorem Zu_le_of_explicit_threshold (k n : ℕ) (hk : 1 ≤ k) (hn : lengthThreshold k ≤ n) :
    Zu n ≤ n / k := by
  have hlev : max (exponentThreshold k) 1 ≤ ellOf n := le_ellOf hn
  have hg : UGood (ellOf n) n := good_ellOf (le_trans (le_max_right _ _) hlev)
  have hz := Zof_small_explicit k (ellOf n) n hk (le_trans (le_max_left _ _) hlev) hg
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  simpa only [Zu, Nat.mul_comm] using hz

/-- An explicit global additive majorant, including every finite-prefix case. -/
theorem Zu_le_div_add_explicit (k n : ℕ) (hk : 1 ≤ k) :
    Zu n ≤ n / k + prefixConstant k := by
  by_cases hn : lengthThreshold k ≤ n
  · exact le_trans (Zu_le_of_explicit_threshold k n hk hn) (Nat.le_add_right _ _)
  · have hp : Zu n ≤ prefixConstant k :=
      Finset.single_le_sum (f := fun m => Zu m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact le_trans hp (Nat.le_add_left _ _)

/-- The enlarged exponent also has an explicit global additive constant. -/
theorem inflated_exponent_le (k n : ℕ) (hk : 1 ≤ k) :
    inflatedExponent n ≤ n / k + inflatedConstant k := by
  have hz := Zu_le_div_add_explicit (16 * k) n (by omega)
  have hd := mul_div_mul_le 16 k n
  unfold inflatedExponent inflatedConstant
  omega

/-- Literal coefficient and degree in the actual source evaluator's existing cost model. -/
theorem source_cost_literal (V : ℕ) (st : St) (hkn : st.sc 2 < st.sc 0) (R : UniReq V (st.sc 0)) :
    (Cmd.run (uniC UP) st).2 ≤ (200 * (4 * 4096 ^ 100) ^ 4) * (V + 1) ^ 2408 := by
  refine le_trans (UCost.uniC_cost_le V st hkn R) ?_
  have h := Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (UCost.YB_le V) 4)
  generalize V + 1 = X at h ⊢
  generalize (4096 : ℕ) ^ 100 = c at h ⊢
  refine le_trans h (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, mul_assoc]

/-- The named exponent meets the external requirements, without choosing an unnamed exponent. -/
theorem inflated_exponent_requirements (n : ℕ) : UniReq (2 ^ inflatedExponent n) n := by
  have hT : zT (ellOf n) n ≤ Zu n := by unfold Zu Zof; omega
  have hC : zC (ellOf n) n ≤ Zu n := by unfold Zu Zof; omega
  have hP : zP (ellOf n) n ≤ Zu n := by unfold Zu Zof; omega
  have hD := deepE_chainMax _ _ _ _ _ hC
  have hmain : MainReq (2 ^ Zu n) K0u (ellOf n) n :=
    mainReq_of (by norm_num) hT hD le_rfl
  have hmono : 2 ^ Zu n ≤ 2 ^ inflatedExponent n :=
    Nat.pow_le_pow_right (by norm_num) (by unfold inflatedExponent; omega)
  refine ⟨hmain.mono hmono, ?_, ?_, ?_, ?_⟩
  · apply le_trans ?_ hmono
    unfold zP at hP
    refine le_trans (NPof_le K0u (Wn K0u (ellOf n) n) (Gs K0u (ellOf n)) (le_refl _) (ellOf n) _
      (Kb_le_Gs (K0 := K0u) (ellOf n) (by norm_num))
      (chain_hyp1 (K0 := K0u) (ellOf n) (by norm_num) n)) ?_
    refine le_trans (pow_le_two_pow_log _ _) (two_pow_le ?_)
    show ellOf n * Gm4 K0u (ellOf n) * (Nat.log 2 (Wn K0u (ellOf n) n + 1) + 1) ≤ Zu n
    omega
  · apply le_trans ?_ hmono
    unfold zP at hP
    exact le_trans (pow_le_two_pow_log _ _) (two_pow_le (by omega))
  · apply le_trans ?_ hmono
    unfold zP at hP
    exact le_trans (le_two_pow_log _).le (two_pow_le (by omega))
  · have hK : Kb K0u (ellOf n) ^ 40 ≤ 2 ^ Zu n := by
      unfold zP at hP
      exact le_trans (pow_le_two_pow_log _ _) (two_pow_le (by omega))
    rw [Kb_succ_pow]
    calc 9 ^ 40 * (Kb K0u (ellOf n) ^ 40) ^ 16 ≤ 2 ^ 127 * (2 ^ Zu n) ^ 16 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hK 16)
      _ = 2 ^ inflatedExponent n := by unfold inflatedExponent; rw [← pow_mul, ← pow_add]; ring_nf

/-- The explicit arithmetic majorant bounds the existing instrumented source evaluator. -/
theorem source_cost_le_majorant (st : St) (hkn : st.sc 2 < st.sc 0) :
    (Cmd.run (uniC UP) st).2 ≤ sourceMajorant (st.sc 0) :=
  source_cost_literal _ st hkn (inflated_exponent_requirements (st.sc 0))

/-- The arithmetic source majorant at every requested rate, with a named explicit constant. -/
theorem source_majorant_rate (k n : ℕ) (hk : 1 ≤ k) :
    sourceMajorant n ≤ sourceConstant k * 2 ^ (n / k) := by
  have hz := inflated_exponent_le (2409 * k) n (by omega)
  have hp := pow_absorb 2408 k (inflatedConstant (2409 * k)) n (inflatedExponent n) hk hz
  unfold sourceMajorant sourceConstant
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hp

/-- Pure arithmetic propagation through the supplied compilation/simulation constants.
This does not assert that these parameters are measured hardware timings. -/
theorem compiled_majorant_rate (Q k0 cc k n : ℕ) (hk : 1 ≤ k) :
    cc * (Q * (n + k0 + 200 * (n + 1) ^ 3 * (sourceMajorant n + 1) + 1) ^ 2 + n + 1) ^ 3 ≤
      compiledConstant Q k0 cc k * 2 ^ (n / k) := by
  exact uni_time_le sourceMajorant Q k0 cc k (sourceConstant (24 * k)) hk
    (fun m => source_majorant_rate (24 * k) m (by omega)) n

end RSA.ExternalRateAudit


/-
Complete license of the adapted upstream proof reasoning:
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- Every explicit public declaration in this independent rate audit. -/
#print axioms RSA.ExternalRateAudit.wThreshold
#print axioms RSA.ExternalRateAudit.bottomThreshold
#print axioms RSA.ExternalRateAudit.chainThreshold
#print axioms RSA.ExternalRateAudit.topThreshold
#print axioms RSA.ExternalRateAudit.exponentThreshold
#print axioms RSA.ExternalRateAudit.lengthThreshold
#print axioms RSA.ExternalRateAudit.prefixConstant
#print axioms RSA.ExternalRateAudit.sourceCoefficient
#print axioms RSA.ExternalRateAudit.inflatedExponent
#print axioms RSA.ExternalRateAudit.inflatedConstant
#print axioms RSA.ExternalRateAudit.sourceMajorant
#print axioms RSA.ExternalRateAudit.sourceConstant
#print axioms RSA.ExternalRateAudit.compiledConstant
#print axioms RSA.ExternalRateAudit.geometric_threshold
#print axioms RSA.ExternalRateAudit.first_top_bound
#print axioms RSA.ExternalRateAudit.second_top_bound
#print axioms RSA.ExternalRateAudit.top_polynomial_bound
#print axioms RSA.ExternalRateAudit.width_bound
#print axioms RSA.ExternalRateAudit.bottom_bound
#print axioms RSA.ExternalRateAudit.chain_bound
#print axioms RSA.ExternalRateAudit.rest_polynomial_bound
#print axioms RSA.ExternalRateAudit.weighted_add
#print axioms RSA.ExternalRateAudit.top_bound
#print axioms RSA.ExternalRateAudit.rest_bound
#print axioms RSA.ExternalRateAudit.Zof_small_explicit
#print axioms RSA.ExternalRateAudit.Zu_le_of_explicit_threshold
#print axioms RSA.ExternalRateAudit.Zu_le_div_add_explicit
#print axioms RSA.ExternalRateAudit.inflated_exponent_le
#print axioms RSA.ExternalRateAudit.source_cost_literal
#print axioms RSA.ExternalRateAudit.inflated_exponent_requirements
#print axioms RSA.ExternalRateAudit.source_cost_le_majorant
#print axioms RSA.ExternalRateAudit.source_majorant_rate
#print axioms RSA.ExternalRateAudit.compiled_majorant_rate
