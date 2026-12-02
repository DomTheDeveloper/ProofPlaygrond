import FactoringCost
import Solution

/-! A uniform deterministic bit-machine bound with a specified exponent as a function of input
    length. The construction of the source program and the compiler are by Rudich and Rousseau.
    The setup below specializes their lemmas to their named, quantitative charge Zu. -/

namespace Factoring.Convergence

open Factoring.Aux Factoring.Aux.Copied Factoring.Aux.Copied.PLib Computability

def allowance (b : ℕ) := 2 ^ (12 * Zu b + 127)

private theorem allRequirements (n : ℕ) : UniReq (allowance n) n := by
  let r := ellOf n
  let Z := Zu n
  have ht : zT r n ≤ Z := by dsimp [Z, r, Zu, Zof]; omega
  have hc : zC r n ≤ Z := by dsimp [Z, r, Zu, Zof]; omega
  have hp : zP r n ≤ Z := by dsimp [Z, r, Zu, Zof]; omega
  have hmain : MainReq (2 ^ Z) K0u r n :=
    mainReq_of (by decide) ht (deepE_chainMax _ _ _ _ _ hc) le_rfl
  have hmono : 2 ^ Z ≤ allowance n := two_pow_le (by change Z ≤ 12*Z+127; omega)
  unfold zP at hp
  have np : NPof K0u r (Ltop (groups r) (grid r) (sOf n)) ≤ 2 ^ Z := by
    apply (NPof_le K0u (Wn K0u r n) (grid r) (le_refl _) r _ (K_le_G _) (chain_hyp1 r (by decide) n)).trans
    apply (pow_le_two_pow_log _ _).trans
    apply two_pow_le
    change r * Gm4 K0u r * (Nat.log 2 (Wn K0u r n + 1) + 1) ≤ Z
    omega
  have small : n + r + 64 ≤ 2 ^ Z := (le_two_pow_log _).le.trans (two_pow_le (by omega))
  have lvl : lvlV (groups r) ≤ 2 ^ Z := by
    apply (pow_le_two_pow_log _ _).trans
    apply two_pow_le
    change (3 * Kb K0u r ^ 6 + 50) * (Nat.log 2 (Kb K0u r + 2) + 1) ≤ Z
    omega
  have kb : groups r ^ 40 ≤ 2 ^ Z := by
    apply (pow_le_two_pow_log _ _).trans
    apply two_pow_le
    change 40 * (Nat.log 2 (Kb K0u r) + 1) ≤ Z
    omega
  refine ⟨hmain.mono hmono, np.trans hmono, lvl.trans hmono, small.trans hmono, ?_⟩
  change Kb K0u (r+1) ^ 40 ≤ 2 ^ (12*Z+127)
  rw [Kb_succ_pow]
  calc 9 ^ 40 * (Kb K0u r ^ 40) ^ 12 ≤ 2 ^ 127 * (2 ^ Z) ^ 12 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left kb 12)
    _ = _ := by rw [← pow_mul, ← pow_add]; ring_nf

private theorem simulationBudget {P Q k c n B : ℕ} (hP : 200 ≤ P)
    (hq : Q ≤ P) (hk : k ≤ P) (hc : c ≤ P) (hn : n ≤ P) (hB : B ≤ P) :
    c * (Q * (n+k+200*(n+1)^3*(B+1)+1)^2 + n + 1)^3 ≤ P ^ 67 := by
  have htwo : P + 1 ≤ P ^ 2 := by
    have := Nat.mul_le_mul_right P (show 2 ≤ P by omega)
    nlinarith
  have hn2 : n+1 ≤ P^2 := by omega
  have hb2 : B+1 ≤ P^2 := by omega
  have h9 : 200*(n+1)^3*(B+1) ≤ P ^ 9 := calc
    _ ≤ P * (P ^ 2) ^ 3 * (P ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul hP (Nat.pow_le_pow_left hn2 3)) hb2
    _ = _ := by ring
  have pp9 : P ≤ P ^ 9 := Nat.le_self_pow (by decide) _
  have h10 : n+k+200*(n+1)^3*(B+1)+1 ≤ P ^ 10 := calc
    _ ≤ 4 * P ^ 9 := by omega
    _ ≤ P * P ^ 9 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have h21 : Q * (n+k+200*(n+1)^3*(B+1)+1)^2 ≤ P ^ 21 := calc
    _ ≤ P * (P^10)^2 := Nat.mul_le_mul hq (Nat.pow_le_pow_left h10 2)
    _ = _ := by ring
  have pp21 : P ≤ P ^ 21 := Nat.le_self_pow (by decide) _
  have h22 : Q * (n+k+200*(n+1)^3*(B+1)+1)^2 + n + 1 ≤ P ^ 22 := calc
    _ ≤ 3 * P ^ 21 := by omega
    _ ≤ P * P ^ 21 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  calc _ ≤ P * (P ^ 22) ^ 3 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h22 3)
    _ = _ := by ring

/-- The upstream audited finite-alphabet machine with its quantitative charge still visible. -/
theorem machineCharge : ∃ M : FactoringMachine, ∃ D : ℕ,
    FactorsWithin M (fun n => 2 ^ (D * (Zu n + 1))) := by
  obtain ⟨a, E, hcost⟩ := uniC_cost
  let B := fun n => a * (allowance n + 1) ^ E
  have spec : CSpec (uniC UP) B := by
    refine ⟨fun st => ?_, uniC_le_one, fun st hkn hN hD _ => uniC_val st hkn hN hD,
      fun st hkn hA => hcost _ st hkn hA (allRequirements _)⟩
    obtain ⟨h1, h2⟩ := uniC_keeps st
    exact ⟨h1 0 (by decide) (by simp [Uni.Wu]), h1 2 (by decide) (by simp [Uni.Wu]),
      h1 4 (by decide) (by simp [Uni.Wu]), fun j hj => h2 j (by omega)⟩
  obtain ⟨hout, hruntime⟩ := drvC_spec _ _ spec
  obtain ⟨Q, k, hcompiled⟩ := timeComp_wrapFn (drvC (uniC UP)) 2
    (fun xs => outOf ((srcOut (drvC (uniC UP)) xs).ar 2))
    (fun xs => 200 * (xs.length+1)^3 * (B xs.length+1)) (fun _ => rfl) hruntime
  obtain ⟨c, M, hfin, hm⟩ := Sim.factoringInTime_of_timeComp (wrapFn (drvC (uniC UP)) 2) _ _
    hcompiled hout (fun n => Q * (n+k+200*(n+1)^3*(B n+1)+1)^2) (fun _ => le_rfl)
  let D := 200 + a + 128 * E + Q + k + c
  refine ⟨M, 67*D, hfin, ?_⟩
  intro n
  let z := Zu n
  let P := 2 ^ (D * (z+1))
  have hd : D ≤ D * (z+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hDP : D ≤ P := hd.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := D * (z+1))))
  have hV : allowance n ≤ P := by
    apply two_pow_le
    change 12*z+127 ≤ D*(z+1)
    have h200 : 200 ≤ D := by dsimp [D]; omega
    have hlarge := Nat.mul_le_mul_right (z+1) h200
    nlinarith
  have hB : B n ≤ P := by
    have he : allowance n + 1 ≤ 2 ^ (12*z+128) := by
      have hn : 1 ≤ 2 ^ (12*z+127) := Nat.one_le_two_pow
      calc allowance n + 1 ≤ 2 ^ (12*z+127) + 2 ^ (12*z+127) := Nat.add_le_add_left hn _
        _ = 2 ^ (12*z+128) := by
          rw [show 12*z+128 = (12*z+127)+1 by omega, pow_succ (2:ℕ) (12*z+127)]
          omega
    calc B n ≤ 2 ^ a * (2 ^ (12*z+128)) ^ E :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left he E)
      _ = 2 ^ (a + (12*z+128)*E) := by rw [← pow_mul, ← pow_add]
      _ ≤ P := by
        apply two_pow_le
        have h0 : a + 128*E ≤ D := by dsimp [D]; omega
        have hlarge := Nat.mul_le_mul_right (z+1) h0
        nlinarith [Nat.zero_le (a*z), Nat.zero_le (E*z)]
  have hn : n ≤ P := (le_trans (by omega : n ≤ n+ellOf n+64) (allRequirements n).small).trans hV
  have hpoly := simulationBudget (P := P) (Q := Q) (k := k) (c := c) (n := n) (B := B n)
    (by dsimp [D] at hDP; omega) (by dsimp [D] at hDP; omega) (by dsimp [D] at hDP; omega)
    (by dsimp [D] at hDP; omega) hn hB
  calc M.time n ≤ _ := hm n
    _ ≤ P ^ 67 := hpoly
    _ = 2 ^ ((67*D)*(Zu n+1)) := by dsimp [P, z]; rw [← pow_mul]; congr 1; ring

/-- A single classical deterministic factoring machine, with an explicit dependence on the
    depth chosen from the bit length. The multiplicative constant is independent of the input. -/
theorem quantitativeFactoring : ∃ M : FactoringMachine, M.FiniteAlphabets ∧ ∃ C : ℕ,
    ∀ b, groups 1 ^ 40 ≤ b →
      (Nat.log 2 (M.time b) : ℚ) ≤ C * (1 + rho ^ (ellOf b) * b) := by
  obtain ⟨M,D,fin,h⟩ := machineCharge
  refine ⟨M,fin,136000*D,?_⟩
  intro b hb
  have hr := (roundThreshold b 1 (by decide)).mpr hb
  have hZ := chargedRate b hr
  have htime := Nat.log_mono_right (b := 2) (h b)
  rw [Nat.log_pow (by decide)] at htime
  have ht : (Nat.log 2 (M.time b) : ℚ) ≤ (D : ℚ) * (Zu b + 1) := by exact_mod_cast htime
  have hmul := mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg D : (0:ℚ) ≤ D)
  push_cast
  nlinarith only [ht, hmul, (Nat.cast_nonneg D : (0:ℚ) ≤ D)]

#print axioms Factoring.Convergence.quantitativeFactoring

end Factoring.Convergence
