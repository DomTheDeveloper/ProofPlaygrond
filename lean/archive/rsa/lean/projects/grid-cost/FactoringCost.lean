import FactoringConvergence

/-! Total-cost comparison for the uniform factoring program. The imported project is pinned
    in the accompanying note. All logarithms in the source's arithmetic cost are base two. -/

namespace Factoring.Convergence

open Factoring.Aux

private theorem costAbsorb (r x C b : ℕ) (h : groups r * x ≤ C * b) :
    (x : ℚ) ≤ C * (rho ^ r * b) := by
  have hk : (48:ℚ) * 2 ^ r ≤ groups r := by exact_mod_cast Kb48_ge r
  have hpow : 0 ≤ rho ^ r := pow_nonneg (by norm_num [rho]) _
  have hp : 1 ≤ (2 * rho) ^ r := one_le_pow₀ (by norm_num [rho])
  have hdisc : 1 ≤ rho ^ r * (groups r : ℚ) := calc
    (1:ℚ) ≤ 48 * (2 * rho) ^ r := by linarith
    _ = rho ^ r * (48 * 2 ^ r) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk hpow
  have hc : (groups r : ℚ) * x ≤ C * b := by exact_mod_cast h
  calc (x : ℚ) ≤ (rho ^ r * groups r) * x := by
         simpa using mul_le_mul_of_nonneg_right hdisc (Nat.cast_nonneg x : (0:ℚ) ≤ x)
    _ = rho ^ r * (groups r * x : ℚ) := by ring
    _ ≤ rho ^ r * (C * b) := mul_le_mul_of_nonneg_left hc hpow
    _ = _ := by ring

private theorem lowerCharge (r b t e : ℕ) (h : groups r ^ 40 ≤ b)
    (ht : t ≤ groups r ^ e) (he : e < 40) : groups r * t ≤ b := by
  have hp : 0 < groups r := lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 r)
  calc groups r * t ≤ groups r * groups r ^ e := Nat.mul_le_mul_left _ ht
    _ = groups r ^ (e + 1) := (pow_succ' _ _).symm
    _ ≤ groups r ^ 40 := Nat.pow_le_pow_right hp (by omega)
    _ ≤ _ := h

private theorem scaleBelowTransform (b r : ℕ) (hb : groups r ^ 40 ≤ b) :
    groups r ^ 9 ≤ 2 ^ sOf b := by
  have hk : 48 ≤ groups r := Kb48_ge48 r
  have h4 : 4 ≤ groups r ^ 4 := le_trans (by omega : 4 ≤ groups r) (Nat.le_self_pow (by decide) _)
  have h : 4 * (groups r ^ 9) ^ 4 ≤ groups r ^ 40 := by
    calc _ ≤ groups r ^ 4 * (groups r ^ 9) ^ 4 := Nat.mul_le_mul_right _ h4
      _ = _ := by ring
  by_contra! hbad
  have hlt := Nat.pow_lt_pow_left hbad (by decide : 4 ≠ 0)
  have := n_le_S b
  omega

private theorem growingFactor (r : ℕ) : 3 * groups r ^ 6 + 50 ≤ groups r ^ 9 := by
  have hk : 48 ≤ groups r := Kb48_ge48 r
  have hsmall : groups r ^ 6 ≤ groups r ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h8 : 48 ≤ groups r ^ 8 := le_trans hk (Nat.le_self_pow (by decide) _)
  have hc := Nat.mul_le_mul_right (groups r ^ 8) hk
  rw [show groups r ^ 9 = groups r * groups r ^ 8 by ring]
  omega

private theorem topCost {r b : ℕ} (good : UGood r b) :
    (zT r b : ℚ) ≤ 60000 * (rho ^ r * b) := by
  apply costAbsorb r _ 60000
  let P := groups r
  let S := 2 ^ sOf b
  have hp : 48 ≤ P := Kb48_ge48 r
  have hb : P ^ 40 ≤ b := good.2.1
  have hn : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by omega : 1 ≤ P)) hb
  have hs : S ^ 4 ≤ 8 * b := by have hh := S_le_n b; change (2 ^ sOf b) ^ 4 ≤ _; omega
  have h9 : P ^ 9 ≤ S := scaleBelowTransform b r hb
  have ht := eTop_split r b (mbn K0u r b)
  have hA := (good_logs good).2.2.2.1
  let A := Nat.log 2 (mbn K0u r b + 16 * b + P + grid r + mulNodes (sOf b) + 64) + 1
  have ha : A ≤ 801 * P := hA
  have hg : grid r + 4 ≤ P ^ 9 := by
    have hh := growingFactor r
    change 3 * groups r ^ 6 + 4 ≤ groups r ^ 9
    omega
  have hpoly : ePolyT P (grid r) (sOf b) b (mbn K0u r b) ≤ 801 * P ^ 10 := by
    change (grid r + 4) * A ≤ _
    calc _ ≤ P ^ 9 * (801 * P) := Nat.mul_le_mul hg ha
      _ = _ := by ring
  have p11 : P * P ^ 10 ≤ b := lowerCharge r b _ 10 hb le_rfl (by decide)
  have hf1 : P * (2160 * S ^ 4 / P) ≤ 2160 * S ^ 4 := Nat.mul_div_le _ _
  have hf2 : P * (grid r * S ^ 3) ≤ 3 * S ^ 4 := by
    change P * (3 * P ^ 6 * S ^ 3) ≤ _
    have h7 : P ^ 7 ≤ P ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    calc _ = 3 * (P ^ 7 * S ^ 3) := by ring
      _ ≤ 3 * (P ^ 9 * S ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h7)
      _ ≤ 3 * (S * S ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h9)
      _ = _ := by ring
  change zT r b ≤ 2160 * S ^ 4 / P +
    (1662 * (grid r * S ^ 3) + ePolyT P (grid r) (sOf b) b (mbn K0u r b)) at ht
  have hm := Nat.mul_le_mul_left P ht
  have htpoly := Nat.mul_le_mul_left P hpoly
  change P * zT r b ≤ 60000 * b
  nlinarith only [hf1, hf2, p11, hm, htpoly, hs]

/-- A common polynomial envelope for the overhead at every vertex of the recursion. -/
private theorem overheadEnvelope (m M W : ℕ) :
    ∀ d L, groups d ≤ M → groups d ^ 2 * L + 2 * d * M ^ 4 ≤ W →
      overhead m d L ≤ 7 + (M ^ 4 + 11) * (Nat.log 2 (W + m + M + M + 64) + 1) := by
  intro d
  induction d with
  | zero =>
    intro L hm _
    have hlog := Nat.log_mono_right (b := 2) (show m + groups 0 + 64 ≤ W + m + M + M + 64 by omega)
    have hl : Nat.log 2 (m + groups 0 + 64) + 1 ≤ Nat.log 2 (W + m + M + M + 64) + 1 := by omega
    change 2 * (Nat.log 2 (m + groups 0 + 64) + 1) ≤ _
    exact le_trans (Nat.mul_le_mul (by omega : 2 ≤ M ^ 4 + 11) hl) (Nat.le_add_left _ _)
  | succ d ih =>
    intro L hm hw
    have hG : grid d ≤ M := by
      rw [groupNext] at hm
      exact le_trans (Nat.le_self_pow (by decide) _) hm
    have hK : groups d ≤ M := le_trans (K_le_G _) hG
    have hp : 0 < groups (d+1) ^ 2 := Nat.pow_pos (lt_of_lt_of_le (by decide : 0 < 48) (Kb48_ge48 (d+1)))
    have hl : L ≤ W := le_trans (by exact Nat.le_mul_of_pos_left L hp)
      (le_trans (Nat.le_add_right _ _) hw)
    have hm4 : M * M * (M * M) = M ^ 4 := by ring
    have hpoly := ePolyL_mono (mb := m) hK hG hl
    rw [hm4] at hpoly
    have hgrid : groups (d + 1) ^ 2 = grid d ^ 4 := by rw [groupNext, ← pow_mul]
    have hstep := N_step (groups d) (grid d) L (Kb48_ge48 d) (K_le_G _)
    rw [show grid d * grid d * (grid d * grid d) = grid d ^ 4 by ring] at hstep
    have hg4 := Nat.pow_le_pow_left hG 4
    rw [hgrid] at hw
    have hprev : groups d ^ 2 * Lnext (groups d) (grid d) L + 2 * d * M ^ 4 ≤ W := by
      rw [show 2 * (d + 1) * M ^ 4 = 2 * d * M ^ 4 + 2 * M ^ 4 by ring] at hw
      omega
    rw [overhead]
    apply max_le
    · have hraise := Nat.mul_le_mul_right (Nat.log 2 (W + m + M + M + 64) + 1)
          (by omega : M ^ 4 + 9 ≤ M ^ 4 + 11)
      omega
    · exact ih _ hK hprev

private theorem chainCost {r b : ℕ} (good : UGood r b) :
    (zC r b : ℚ) ≤ 40000 * (rho ^ r * b) := by
  let P := groups r
  let G := grid r
  let m := mbn K0u r b
  let L := Ltop P G (sOf b)
  let W := Wn K0u r b
  let H := P ^ 2
  have hb : P ^ 40 ≤ b := good.2.1
  have hp : 48 ≤ P := Kb48_ge48 r
  have pg : P ≤ G := K_le_G P
  have hG : ∀ i < r, grid i ^ 4 ≤ H := by
    intro i hi
    have hh := Nat.pow_le_pow_left (Kb48_mono (show i+1 ≤ r by omega)) 2
    change groups (i+1) ^ 2 ≤ H at hh
    rwa [groupNext, ← pow_mul] at hh
  have hc := chainExponent m r L H hG
  have ht : width r L ≤ 13104 * (b : ℚ) := by
    unfold width; exact_mod_cast (topWidth b r hb).2
  have hw : 0 ≤ width r L := by unfold width; positivity
  have hsc := scaleBounds r
  have hdiv : width r L / scale P ≤ width r L :=
    (div_le_iff₀ (by linarith [hsc.1] : 0 < scale (groups r))).mpr
      (by linarith [mul_le_mul_of_nonneg_left hsc.1 hw])
  have core := mul_le_mul_of_nonneg_left (le_trans hdiv ht)
    (by dsimp [rho]; positivity : 0 ≤ 2 * rho ^ r)
  have he : overhead m r L ≤ 7 + (G ^ 4 + 11) * (Nat.log 2 (W + m + G + G + 64) + 1) :=
    overheadEnvelope m G W r L pg (by
      have hh := chain_hyp1 (K0 := K0u) r (le_refl _) b
      have heq : Gm4 K0u r = G ^ 4 := by change G * G * (G * G) = _; ring
      rwa [heq] at hh)
  have hg : G ^ 4 ≤ P ^ 36 := by
    have hh := (good_bounds good).2.1
    change G * G * (G * G) ≤ P ^ 36 at hh
    simpa only [show G * G * (G * G) = G ^ 4 by ring] using hh
  have hl : Nat.log 2 (W + m + G + G + 64) + 1 ≤ 801 * P := (good_logs good).2.2.2.2.1
  have p36 : 1 ≤ P ^ 36 := Nat.one_le_pow _ _ (by omega)
  have p37 : 1 ≤ P ^ 37 := Nat.one_le_pow _ _ (by omega)
  have hlift : (G ^ 4 + 11) * (Nat.log 2 (W + m + G + G + 64) + 1) ≤ 9612 * P ^ 37 := by
    calc _ ≤ 12 * P ^ 36 * (801 * P) := Nat.mul_le_mul (by omega) hl
      _ = _ := by ring
  have hE : P * overhead m r L ≤ 10000 * b := calc
    _ ≤ P * (10000 * P ^ 37) := Nat.mul_le_mul_left P (by omega)
    _ = 10000 * (P * P ^ 37) := by ring
    _ ≤ 10000 * b := Nat.mul_le_mul_left _ (lowerCharge r b _ 37 hb le_rfl (by decide))
  have hr : r ≤ P := (lt_Kb48 r).le
  have hPad : P * ((4 * r + 1) * H) ≤ 5 * b := calc
    _ ≤ P * (5 * P * H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 5 * (P * P ^ 3) := by dsimp [H]; ring
    _ ≤ 5 * b := Nat.mul_le_mul_left _ (lowerCharge r b _ 3 hb le_rfl (by decide))
  have overheadR := costAbsorb r _ _ b hE
  have padR := costAbsorb r _ _ b hPad
  push_cast at padR
  change (chainMax m K0u r L : ℚ) ≤ _
  have hpos : (0:ℚ) ≤ rho ^ r * b := by dsimp [rho]; positivity
  apply hc.trans
  apply (add_le_add (add_le_add core overheadR) padR).trans
  push_cast
  nlinarith only [hpos]

private theorem bookkeepingCost {r b : ℕ} (good : UGood r b) :
    (zP r b : ℚ) ≤ 36000 * (rho ^ r * b) := by
  apply costAbsorb r _ 36000
  let P := groups r
  have hp : 48 ≤ P := Kb48_ge48 r
  have hb : P ^ 40 ≤ b := good.2.1
  obtain ⟨_, _, h37, _⟩ := good_bounds good
  obtain ⟨a1, a2, a3, _, _, _, a7⟩ := good_logs good
  have a4 : Nat.log 2 P + 1 ≤ 801 * P := (Nat.add_le_add_right
    (Nat.log_mono_right (b := 2) (show P ≤ P + 2 by omega)) 1).trans a7
  have p1 : P ≤ P ^ 38 := Nat.le_self_pow (by decide) _
  have h1 : r * Gm4 K0u r * (Nat.log 2 (Wn K0u r b + 1) + 1) ≤ 801 * P ^ 38 := calc
    _ ≤ P ^ 37 * (801 * P) := Nat.mul_le_mul h37 a2
    _ = _ := by ring
  have h5 : (3 * P ^ 6 + 50) * (Nat.log 2 (P + 2) + 1) ≤ 801 * P ^ 38 := calc
    _ ≤ P ^ 9 * (801 * P) := Nat.mul_le_mul (growingFactor r) a7
    _ = 801 * P ^ 10 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < P) (by decide))
  have hcap : 801 * P ≤ 801 * P ^ 38 := Nat.mul_le_mul_left _ p1
  change Nat.log 2 (mbn K0u r b) + 1 ≤ 801 * P at a1
  change Nat.log 2 (b + r + 64) + 1 ≤ 801 * P at a3
  have hsum : zP r b ≤ 36000 * P ^ 38 := by
    change r * Gm4 K0u r * (Nat.log 2 (Wn K0u r b + 1) + 1) + (Nat.log 2 (mbn K0u r b) + 1) +
      (Nat.log 2 (b + r + 64) + 1) + 40 * (Nat.log 2 P + 1) +
      (3 * P ^ 6 + 50) * (Nat.log 2 (P + 2) + 1) ≤ _
    omega
  calc P * zP r b ≤ P * (36000 * P ^ 38) := Nat.mul_le_mul_left _ hsum
    _ = 36000 * (P * P ^ 38) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (lowerCharge r b _ 38 hb le_rfl (by decide))

/-- The top, every recursive level, all paths, moduli, and setup costs counted in Zu. -/
theorem chargedRate (b : ℕ) (hb : 1 ≤ ellOf b) :
    (Zu b : ℚ) ≤ 136000 * (rho ^ ellOf b * b) := by
  have good := good_ellOf hb
  have total := add_le_add (add_le_add (topCost good) (chainCost good)) (bookkeepingCost good)
  unfold Zu Zof
  push_cast
  linarith only [total]

#print axioms Factoring.Convergence.chargedRate

end Factoring.Convergence
