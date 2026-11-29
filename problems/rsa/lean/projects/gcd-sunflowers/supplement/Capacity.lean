import CapacityCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sharp upper bound and its matching limit. The two external inputs of
`capacity_limits` are an exponential sunflower estimate and the squarefree
block lower estimate. No asymptotic upper estimate is assumed. -/
namespace SunflowerCapacity
open Filter Real Finset
open scoped Topology

noncomputable def rankCap (s : ℝ) (k : ℕ) : ℕ := ⌊exp (s*k)⌋₊
noncomputable def normal (r : ℕ) (sf : Bool) (N : ℕ) :=
  log (extremum r N sf) * log (log N) / log N

theorem zero_rate {r : ℕ} (hr : 3 ≤ r) : 0 ∈ rates r := by
  let U : Finset Layer := {⟨0,0⟩}
  have one : Attainable r 1 1 := by
    refine ⟨{U}, by simp, by simp [U], ?_⟩
    rintro ⟨G,hG,hc,_⟩
    have := Finset.card_le_card hG
    simp at this
    omega
  exact ⟨1,1,by decide,by decide,one,by simp⟩

theorem rates_bounded {r B : ℕ} (_hB : 0 < B)
    (bounded : ∀ k q, Attainable r k q → q ≤ B^k) : BddAbove (rates r) := by
  refine ⟨log B, ?_⟩
  rintro x ⟨k,q,hk,hq,hf,rfl⟩
  apply (div_le_iff₀ (by exact_mod_cast hk : (0:ℝ)<k)).2
  have h := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast hq)
    (show (q:ℝ) ≤ (B:ℝ)^k by exact_mod_cast bounded k q hf)
  simpa [log_pow, mul_comm] using h

theorem cap_bound {r : ℕ} (bounded : BddAbove (rates r)) : CapBound r (rankCap (sigma r)) := by
  intro k F hu large
  by_contra free
  have hf : Attainable r k F.card := ⟨F,rfl,hu,free⟩
  by_cases hk : k = 0
  · subst k
    have sub : F ⊆ {∅} := by intro A h; simpa using (Finset.card_eq_zero.mp (hu A h))
    have le := Finset.card_le_card sub
    simp [rankCap] at large le
    omega
  · have hp : 0 < F.card := by omega
    have hr : log (F.card:ℝ)/(k:ℝ) ∈ rates r := ⟨k,F.card,by omega,hp,hf,rfl⟩
    have hh := (div_le_iff₀ (show (0:ℝ)<k by exact_mod_cast Nat.pos_of_ne_zero hk)).mp
      (le_csSup bounded hr)
    have hle : (F.card:ℝ) ≤ exp (sigma r * k) := by
      rw [← Real.exp_log (show (0:ℝ)<F.card by exact_mod_cast hp)]
      exact Real.exp_le_exp.mpr hh
    exact (Nat.not_lt_of_ge (Nat.le_floor hle)) large

private theorem exponent_le {b j N : ℕ} (hb : 0 < b) (h : b^j ≤ N) :
    (j:ℝ)*log b ≤ log N := by
  simpa only [log_pow] using Real.log_le_log
    (pow_pos (show (0:ℝ)<b by exact_mod_cast hb) j)
    (show (b:ℝ)^j ≤ N by exact_mod_cast h)

private theorem extremum_le (r N : ℕ) (hr : 3 ≤ r) : extremum r N true ≤ extremum r N false := by
  apply csSup_le_csSup
  · exact ⟨N,fun _ ⟨A,hA,_,_,h⟩ => h ▸ (by simpa using card_le_card hA)⟩
  · refine ⟨0,∅,empty_subset _,?_,by simp,rfl⟩
    intro S hS hs hd
    have hS' : S = ∅ := Finset.subset_empty.mp hS
    simp [hS'] at hs
    omega
  · exact fun _ ⟨A,hA,hf,_,h⟩ => ⟨A,hA,hf,by simp,h⟩

/-- Explicit majorant after multiplying the logarithm by log(log N)/log N. -/
noncomputable def majorant (s L : ℝ) :=
  2 / log L + 4 * ((log L)^2 / L) + s / (1 - 3 * (log (log L) / log L))

theorem majorant_limit (s : ℝ) : Tendsto (majorant s) atTop (𝓝 s) := by
  have a : Tendsto (fun L : ℝ => 2 / log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have b : Tendsto (fun L : ℝ => log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have c : Tendsto (fun L : ℝ => log (log L) / log L) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_atTop
  have e := (tendsto_const_nhds (x := (s:ℝ))).div
    (tendsto_const_nhds.sub (c.const_mul 3)) (by norm_num : (1:ℝ) - 3*0 ≠ 0)
  unfold majorant
  simpa [Pi.add_def,Pi.mul_def,Pi.div_def,Pi.sub_def] using (a.add (b.const_mul 4)).add e

theorem upper_eventually {r : ℕ} (hr : 3 ≤ r) (bounded : BddAbove (rates r)) :
    ∀ᶠ N : ℕ in atTop, normal r false N ≤ majorant (sigma r) (log N) := by
  let s := sigma r
  have hs : 0 ≤ s := le_csSup bounded (zero_rate hr)
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_log_atTop.comp hl
  have ratio : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [hl.eventually (eventually_ge_atTop (2:ℝ)),
    hl.eventually (eventually_ge_atTop (2 / log 2 : ℝ)),
    ht.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually (ratio.eventually_lt_const (by norm_num : (0:ℝ)<1/6))] with N hL hB ht hfrac
  set L : ℝ := log N
  set t := log L
  change 2 ≤ L at hL
  change 2 / log 2 ≤ L at hB
  change 2 ≤ t at ht
  change log t / t < 1/6 at hfrac
  have hLp : 0 < L := by linarith
  have htp : 0 < t := by linarith
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have small := (div_lt_iff₀ htp).mp hfrac
  set delta := t - 3*log t
  have hd : 1 ≤ delta := by dsimp [delta]; linarith
  have hdp : 0 < delta := by linarith
  set y := L/t^3
  have hy : 0 < y := by dsimp [y]; positivity
  have hylog : log y = delta := by simp [y,delta,t,Real.log_div hLp.ne' (pow_ne_zero 3 htp.ne'),log_pow]
  let T := ⌊y⌋₊
  let E := ⌊L/log 2⌋₊
  let K := ⌊L/delta⌋₊
  have boundE (j : ℕ) (h : 2^j ≤ N) : j ≤ E :=
    Nat.le_floor ((le_div_iff₀ h2).2 (by simpa using exponent_le (by decide : 0<2) h))
  have boundK (j : ℕ) (h : (T+1)^j ≤ N) : j ≤ K := by
    have hx := exponent_le (Nat.succ_pos T) h
    push_cast at hx
    have hlb : delta ≤ log ((T:ℝ)+1) := hylog ▸ Real.log_le_log hy (Nat.lt_floor_add_one y).le
    exact Nat.le_floor ((le_div_iff₀ hdp).2 ((mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg j)).trans hx))
  have mono : Monotone (rankCap s) :=
    fun i j h => Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs))
  have hf := f_le_of_power_bounds hr mono (cap_bound bounded) boundE boundK
  have hcap : (rankCap s K : ℝ) ≤ exp (s*K) := Nat.floor_le (exp_nonneg _)
  have he : (E:ℝ) ≤ L/log 2 := Nat.floor_le (by positivity)
  have hk : (K:ℝ) ≤ L/delta := Nat.floor_le (by positivity)
  have hT : (T:ℝ) ≤ y := Nat.floor_le hy.le
  have eplus : (E:ℝ)+1 ≤ L^2 := by
    have lb := (div_le_iff₀ h2).mp hB
    have inv : 1 / log 2 ≤ L/2 := (div_le_iff₀ h2).2 (by linarith)
    have := mul_le_mul_of_nonneg_left inv hLp.le
    rw [← mul_div_assoc, mul_one] at this
    nlinarith
  have kplus : (K:ℝ)+1 ≤ L^2 := by
    have hh : L/delta ≤ L := (div_le_iff₀ hdp).2 (by nlinarith)
    nlinarith
  have logE : log ((E:ℝ)+1) ≤ 2*t := by simpa [log_pow,t] using Real.log_le_log (by positivity) eplus
  have logK : log ((K:ℝ)+1) ≤ 2*t := by simpa [log_pow,t] using Real.log_le_log (by positivity) kplus
  have val : (extremum r N false:ℝ) ≤ (((E:ℝ)+1)^(T+1)*((K:ℝ)+1))*exp (s*K) := by
    calc
      _ ≤ (((E:ℝ)+1)^(T+1)*((K:ℝ)+1))*(rankCap s K:ℝ) := by exact_mod_cast hf
      _ ≤ _ := by gcongr
  have logF : log (extremum r N false) ≤ (y+1)*(2*t)+2*t+s*(L/delta) := by
    by_cases pos : 0 < extremum r N false
    · have h := Real.log_le_log (show (0:ℝ)<extremum r N false by exact_mod_cast pos) val
      rw [Real.log_mul (by positivity) (exp_ne_zero _),Real.log_mul (by positivity) (by positivity),
        log_pow,log_exp] at h
      push_cast at h
      exact h.trans (add_le_add (add_le_add (mul_le_mul (by linarith : (T:ℝ)+1 ≤ y+1) logE
        (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) E])) (by positivity)) logK)
        (mul_le_mul_of_nonneg_left hk hs))
    · simp [show extremum r N false = 0 by omega]
      positivity
  change log (extremum r N false) * t / L ≤ _
  calc
    _ ≤ ((y+1)*(2*t)+2*t+s*(L/delta))*t/L := by gcongr
    _ = majorant s L := by
      have den : 1-3*(log t/t) ≠ 0 := by
        intro he; have := (div_lt_iff₀ htp).mp hfrac; nlinarith [div_mul_cancel₀ (log t) htp.ne']
      change ((L/t^3+1)*(2*t)+2*t+s*(L/delta))*t/L =
        2/t+4*(t^2/L)+s/(1-3*(log t/t))
      field_simp [hLp.ne',htp.ne',hdp.ne',den,delta]
      ring

/-- The squarefree block estimate, expressed with the interval extremum. -/
def BlockLower (r : ℕ) : Prop :=
  ∀ k q : ℕ, 0 < k → 1 < q → Attainable r k q → ∀ c : ℝ, 0 < c →
    c < log q / k → ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(c/log (log N)) ≤ (extremum r N true:ℝ)

private theorem normalized_nonneg (r : ℕ) (sf : Bool) {N : ℕ}
    (hL : 1 < log N) : 0 ≤ normal r sf N := by
  unfold normal
  exact div_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (log_pos hL).le) (by linarith)

theorem capacity_limits {r B : ℕ} (hr : 3 ≤ r) (hB : 0 < B)
    (uniform : ∀ k q, Attainable r k q → q ≤ B^k) (blocks : BlockLower r) :
    Tendsto (normal r false) atTop (𝓝 (sigma r)) ∧
    Tendsto (normal r true) atTop (𝓝 (sigma r)) := by
  have bounded := rates_bounded hB uniform
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have big := hl.eventually (eventually_gt_atTop (1:ℝ))
  have mono : ∀ᶠ N : ℕ in atTop, normal r true N ≤ normal r false N := by
    filter_upwards [big] with N hN
    have logle : log (extremum r N true) ≤ log (extremum r N false) := by
      by_cases pos : 0 < extremum r N true
      · exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast extremum_le r N hr)
      · simpa [show extremum r N true = 0 by omega] using Real.log_natCast_nonneg (extremum r N false)
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ log (N:ℝ))
    exact mul_le_mul_of_nonneg_right logle (log_pos hN).le
  have lower (a : ℝ) (ha : a < sigma r) : ∀ᶠ N : ℕ in atTop, a < normal r true N := by
    by_cases neg : a < 0
    · filter_upwards [big] with N hN using neg.trans_le (normalized_nonneg r true hN)
    obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup (show (rates r).Nonempty from ⟨0,zero_rate hr⟩) ha
    obtain ⟨k,q,hk,hq,hf,rfl⟩ := hx
    obtain ⟨b,hab,hbr⟩ := exists_between hax
    have hb : 0 < b := lt_of_le_of_lt (le_of_not_gt neg) hab
    have hq' : 1 < q := by
      by_contra! le
      have : q = 1 := by omega
      simp [this] at hbr
      linarith
    filter_upwards [big,blocks k q hk hq' hf b hb hbr,eventually_ge_atTop (1:ℕ)] with N hL h hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have ht : 0 < log (log (N:ℝ)) := log_pos hL
    have hLp : 0 < log (N:ℝ) := by linarith
    have eq := Real.log_le_log (Real.rpow_pos_of_pos hn _) h
    rw [Real.log_rpow hn] at eq
    refine hab.trans_le ((le_div_iff₀ hLp).2 ?_)
    calc
      _ = (b/log (log (N:ℝ))*log N)*log (log (N:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right eq ht.le
  have upper (b : ℝ) (hb : sigma r < b) : ∀ᶠ N : ℕ in atTop, normal r false N < b := by
    filter_upwards [upper_eventually hr bounded,((majorant_limit (sigma r)).comp hl).eventually_lt_const hb]
      with N hu hb' using lt_of_le_of_lt hu hb'
  constructor
  · apply tendsto_order.2
    refine ⟨?_,upper⟩
    intro a ha
    filter_upwards [lower a ha,mono] with N h₁ h₂ using lt_of_lt_of_le h₁ h₂
  · apply tendsto_order.2
    refine ⟨lower,?_⟩
    intro b hb
    filter_upwards [mono,upper b hb] with N h₁ h₂ using lt_of_le_of_lt h₁ h₂

end SunflowerCapacity
