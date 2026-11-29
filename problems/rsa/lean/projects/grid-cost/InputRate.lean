import MachineRate
import SharpLog

/-! The running time of the modified finite-alphabet factoring machine with the
    round number eliminated. The terminal-width estimate also has a matching lower bound. -/

namespace Factoring.Convergence
open Factoring.Aux

private noncomputable def shift : ℝ := Real.log 9 / 11
private noncomputable def origin : ℝ := Real.log 48 + shift
noncomputable def logCoordinate (b : ℕ) : ℝ := (Real.log b / 40 + shift) / origin

private theorem shift_pos : 0 < shift := div_pos (Real.log_pos (by norm_num)) (by norm_num)
private theorem origin_pos : 0 < origin := add_pos (Real.log_pos (by norm_num)) shift_pos

private theorem logGroups (r : ℕ) : Real.log (groups r) = (12 : ℝ)^r * origin - shift := by
  induction r with
  | zero => simp [groups, Kb, K0u, origin]
  | succ r ih =>
    have pos : (0 : ℝ) < groups r := by exact_mod_cast (show 0 < groups r from lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 r))
    rw [show groups (r+1) = 9 * groups r ^ 12 from Kb_succ _ _]
    push_cast
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ pos.ne'), Real.log_pow, ih, pow_succ]
    norm_num
    unfold shift
    ring

/-- The chosen whole number of rounds sits between consecutive exact thresholds. -/
theorem depthWindow (b : ℕ) (hb : groups 1 ^ 40 ≤ b) :
    (12 : ℝ)^(ellOf b) ≤ logCoordinate b ∧ logCoordinate b < (12 : ℝ)^(ellOf b + 1) := by
  let r := ellOf b
  have hr : 1 ≤ r := (roundThreshold b 1 (by decide)).mpr hb
  have lo : groups r ^ 40 ≤ b := Kb_ellOf_le hr
  have hi : b < groups (r+1) ^ 40 := lt_Kb_ellOf b
  have hk : (0:ℝ) < groups r := by exact_mod_cast (show 0 < groups r from lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 r))
  have hbpos : (0:ℝ) < b := (pow_pos hk 40).trans_le (by exact_mod_cast lo)
  have l := Real.log_le_log (pow_pos hk 40) (show (groups r : ℝ)^40 ≤ b by exact_mod_cast lo)
  have h := Real.log_lt_log hbpos (show (b:ℝ) < (groups (r+1) : ℝ)^40 by exact_mod_cast hi)
  rw [Real.log_pow, logGroups] at l h
  change (12 : ℝ)^r ≤ (Real.log b / 40 + shift) / origin ∧
      (Real.log b / 40 + shift) / origin < (12 : ℝ)^(r+1)
  constructor
  · apply (le_div_iff₀ origin_pos).mpr
    norm_num at l
    linarith only [l]
  · apply (div_lt_iff₀ origin_pos).mpr
    norm_num at h
    linarith only [h]

private theorem geomCoversOne (r : ℕ) :
    1 ≤ (11/12:ℝ)^r * (groups r : ℝ) := by
  have bound : (2:ℕ)^r ≤ groups r := by
    calc (2:ℕ)^r = 1*2^r := by simp
         _ ≤ 48*2^r := Nat.mul_le_mul_right _ (by decide)
         _ ≤ _ := Kb48_ge r
  have t : (2 : ℝ)^r ≤ groups r := by exact_mod_cast bound
  have h := mul_le_mul_of_nonneg_left t (show 0 ≤ (11/12:ℝ)^r by positivity)
  rw [← mul_pow] at h
  exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ (11/12)*2)).trans h

/-- Machine-time upper bound and exact two-sided size of the literal terminal enumeration.
    The input coordinate is affine in the natural logarithm of the bit length. -/
theorem machineAndTerminal : ∃ M : FactoringMachine, M.FiniteAlphabets ∧ ∃ C : ℝ,
    0 < C ∧ ∀ b, groups 1 ^ 40 ≤ b →
      (Nat.log 2 (M.time b) + 1 : ℝ) * (logCoordinate b)^gamma ≤ C * b ∧
      79 * (b:ℝ) ≤ (terminalBits b : ℝ) * (logCoordinate b)^gamma ∧
      (terminalBits b : ℝ) * (logCoordinate b)^gamma ≤ 15273 * b := by
  obtain ⟨M,fin,c,tm⟩ := quantitativeFactoring
  refine ⟨M,fin,3*((c:ℝ)+1),by positivity,?_⟩
  intro b hb
  let r := ellOf b
  let w : ℝ := (11/12:ℝ)^r
  let u : ℝ := (logCoordinate b)^gamma
  have hr : 1 ≤ r := (roundThreshold b 1 (by decide)).mpr hb
  have hbase : groups r ^ 40 ≤ b := Kb_ellOf_le hr
  have hk : 0 < groups r := lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 r)
  have wpos : 0 ≤ w := by dsimp [w]; positivity
  have hs := depthWindow b hb
  obtain ⟨h1,h2⟩ := scheduleSandwich r hs.1 hs.2
  change 1 ≤ w*u at h1
  change w*u < 12/11 at h2
  have upos : 0 ≤ u := Real.rpow_nonneg ((show (0:ℝ) ≤ 12^r by positivity).trans hs.1) _
  have base : (groups r:ℝ) ≤ b := by
    exact_mod_cast (le_trans (Nat.le_self_pow (by decide : 40 ≠ 0) _) hbase)
  have wb : 1 ≤ w*b := (geomCoversOne r).trans (mul_le_mul_of_nonneg_left base wpos)
  have hb0 : (0:ℝ) ≤ b := by positivity
  have cb : 0 ≤ (c:ℝ) := by positivity
  have tick : (Nat.log 2 (M.time b):ℝ) ≤ c*(1+w*b) := by
    have t := tm b hb
    simpa [w, r, rho] using (Rat.cast_le (K := ℝ)).mpr t
  have tick' : (Nat.log 2 (M.time b):ℝ) + 1 ≤ (2*(c:ℝ)+1)*(w*b) := by
    nlinarith only [tick, wb, mul_le_mul_of_nonneg_left wb cb]
  have g3 : (groups r:ℝ)^3 ≤ b := by
    exact_mod_cast (le_trans (Nat.pow_le_pow_right hk (by decide : 3 ≤ 40)) hbase)
  have pad : (groups r:ℝ)^2 ≤ w*b := by
    have aux := mul_le_mul_of_nonneg_right (geomCoversOne r) (sq_nonneg (groups r : ℝ))
    calc (groups r : ℝ)^2 ≤ w*(groups r : ℝ)^3 := by dsimp [w]; nlinarith only [aux]
         _ ≤ _ := mul_le_mul_of_nonneg_left g3 wpos
  obtain ⟨ltf,utf⟩ := terminalInBits b r hbase
  change rho^r * (79*(b:ℚ)) ≤ (groups 0:ℚ)^2 * _ at ltf
  have lterm : w*(79*b) ≤ (terminalBits b:ℝ) := by
    simpa [w, terminalBits, r, rho] using (Rat.cast_le (K := ℝ)).mpr ltf
  have uterm : (terminalBits b:ℝ) ≤ (41/40:ℝ)*w*(13104*b)+(123/5:ℝ)*(groups r:ℝ)^2 := by
    unfold width at utf
    simpa [w, terminalBits, r, rho] using (Rat.cast_le (K := ℝ)).mpr utf
  have uterm' : (terminalBits b:ℝ) ≤ 14000*(w*b) := by
    nlinarith only [uterm, pad, wb]
  have low := mul_le_mul_of_nonneg_left h1 hb0
  have high := mul_le_mul_of_nonneg_left h2.le hb0
  constructor
  · have t := mul_le_mul_of_nonneg_right tick' upos
    have aux := mul_le_mul_of_nonneg_left high (show 0 ≤ 2*(c:ℝ)+1 by positivity)
    change _ * u ≤ _
    nlinarith only [t, aux, mul_nonneg cb hb0, hb0]
  constructor
  · have t := mul_le_mul_of_nonneg_right lterm upos
    change _ ≤ _ * u
    nlinarith only [t, low]
  · have t := mul_le_mul_of_nonneg_right uterm' upos
    change _ * u ≤ _
    nlinarith only [t, high, hb0]

/-- The actual machine time, with no lower bound on the input length and no scheduled
    depth or coordinate in the statement. -/
theorem allLengths : ∃ M : FactoringMachine, M.FiniteAlphabets ∧ ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ,
    (M.time b : ℝ) ≤ (2:ℝ) ^
      (C * ((b:ℝ)+1) / (1 + Real.log ((b:ℝ)+1))^gamma) := by
  obtain ⟨M,fin,c,hc,ht⟩ := machineAndTerminal
  let B := groups 1 ^ 40
  let S := (Finset.range B).sup (fun j => Nat.log 2 (M.time j) + 1)
  let D : ℝ := 2 + 40*origin
  let U : ℝ := (1+(B:ℝ))^gamma
  let C : ℝ := c*D^gamma + S*U + 1
  have dpos : 0 < D := by dsimp [D]; linarith only [origin_pos]
  have upos : 0 ≤ U := Real.rpow_nonneg (by positivity) _
  have big : 0 ≤ c*D^gamma := mul_nonneg hc.le (Real.rpow_nonneg dpos.le _)
  have sm : 0 ≤ (S:ℝ)*U := mul_nonneg (by positivity) upos
  have cpos : 0 < C := by dsimp [C]; linarith
  refine ⟨M,fin,C,cpos,?_⟩
  intro b
  let n : ℝ := (b:ℝ)
  let L : ℝ := 1 + Real.log (n+1)
  let ticks : ℕ := Nat.log 2 (M.time b) + 1
  have n0 : 0 ≤ n := by dsimp [n]; positivity
  have lpos : 0 < L := by
    have a := Real.log_nonneg (show 1 ≤ n+1 by linarith)
    dsimp [L]; linarith
  have tick0 : (0:ℝ) ≤ ticks := by positivity
  have goal : (ticks:ℝ)*L^gamma ≤ C*(n+1) := by
    by_cases hb : B ≤ b
    · have hbu : 1 ≤ logCoordinate b := by
        have win := (depthWindow b hb).1
        exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 12)).trans win
      have bpos : 0 < b := lt_of_lt_of_le (Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 1))) hb
      have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast bpos
      have logsum : Real.log (n+1) ≤ Real.log 2 + Real.log n := by
        rw [← Real.log_mul (by norm_num) (by linarith : n ≠ 0)]
        exact Real.log_le_log (by linarith) (by linarith)
      have defining : logCoordinate b * origin = Real.log n / 40 + shift := by
        unfold logCoordinate
        exact div_mul_cancel₀ _ origin_pos.ne'
      have hh : L ≤ D * logCoordinate b := by
        have log2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
        dsimp [L,D]
        nlinarith only [logsum, log2, hbu, defining, shift_pos]
      have scaling := Real.rpow_le_rpow lpos.le hh gamma_pos.le
      rw [Real.mul_rpow dpos.le (by linarith only [hbu])] at scaling
      have charged : (ticks:ℝ) * (logCoordinate b)^gamma ≤ c*n := by
        simpa [ticks,n] using (ht b hb).1
      have h1 := mul_le_mul_of_nonneg_left scaling tick0
      have h2 := mul_le_mul_of_nonneg_left charged (Real.rpow_nonneg dpos.le gamma)
      have smallcost := mul_nonneg n0 sm
      dsimp [C]
      nlinarith only [h1,h2,smallcost,sm,big,n0]
    · have hsmall : b ∈ Finset.range B := Finset.mem_range.mpr (Nat.lt_of_not_ge hb)
      have hbound : ticks ≤ S := Finset.le_sup (f := fun j => Nat.log 2 (M.time j)+1) hsmall
      have tb : (ticks:ℝ) ≤ S := by exact_mod_cast hbound
      have hb' : n ≤ B := by dsimp [n]; exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hb))
      have hl : L ≤ 1+(B:ℝ) := by
        have ll := Real.log_le_sub_one_of_pos (show 0 < n+1 by linarith)
        dsimp [L]; linarith
      have h1 := mul_le_mul tb (Real.rpow_le_rpow lpos.le hl gamma_pos.le)
        (Real.rpow_nonneg lpos.le _) (by positivity : 0 ≤ (S:ℝ))
      change (ticks:ℝ)*L^gamma ≤ (S:ℝ)*U at h1
      have h2 : C ≤ C*(n+1) := by nlinarith only [mul_nonneg cpos.le n0]
      exact (le_trans h1 (by dsimp [C]; linarith only [big] : (S:ℝ)*U ≤ C)).trans h2
  have step : (ticks:ℝ) ≤ C*(n+1)/L^gamma := (le_div_iff₀ (Real.rpow_pos_of_pos lpos _)).mpr goal
  have bounded : M.time b ≤ 2^ticks := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M.time b)).le
  calc (M.time b:ℝ) ≤ (2:ℝ)^ticks := by exact_mod_cast bounded
       _ = (2:ℝ)^(ticks:ℝ) := (Real.rpow_natCast _ _).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) step

#print axioms Factoring.Convergence.allLengths

#print axioms Factoring.Aux.exists_good_six
#print axioms Factoring.Convergence.machineAndTerminal

end Factoring.Convergence
