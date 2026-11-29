module

public import GcdBlocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

/-! Convert finite sunflower-free set systems to eventual bounds for Erdős #535.
The definition of `Erdos535.f` is from the Formal Conjectures project (Apache 2.0). -/

@[expose] public section
open Filter Real
namespace Erdos535

noncomputable def f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}

theorem card_le_f_of_no_tuple {s r N : ℕ} (hr : s ≤ r) {A : Finset ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) (hfree : ¬ GcdBlocks.HasGcdSubset s A) : A.card ≤ f r N := by
  classical
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨B, hB, _, rfl⟩
    simpa using Finset.card_le_card hB
  refine ⟨A, hAN, ?_, rfl⟩
  intro S hS hR
  rintro ⟨d, hd⟩
  let e : ↥S ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hR)
  let g : Fin s → ↥S := e.symm ∘ (Fin.castLEEmb hr)
  have gi : Function.Injective (fun i => (g i).val) :=
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLEEmb hr).injective)
  exact hfree ⟨fun i => (g i).val, gi, fun i => hS (g i).property, d,
    fun i j hij => hd (g i).property (g j).property (fun he => hij (gi he))⟩

private theorem log_slack {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, log x ≤ η*x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hη, eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
    abs_of_nonneg (show 0 ≤ x by linarith), id_eq] using hx

private theorem enough_primes (estimate : ∀ {x : ℝ}, 1 < x →
    ((x-1)*log 2-log (x+2))/log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)) : ∀ᶠ x : ℝ in atTop,
    (log 2 / 2)*x / log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (4:ℝ), log_slack (show 0 < log 2/8 by positivity)]
    with x hx hlog
  have hxp : 0 < x := by linarith
  have hxx : x+2 ≤ x^2 := by nlinarith [sq_nonneg (x-2)]
  have hb : log (x+2) ≤ 2*log x := (log_le_log (by positivity) hxx).trans_eq (log_pow x 2)
  apply le_trans _ (estimate (by linarith : 1 < x))
  apply div_le_div_of_nonneg_right _ (log_nonneg (by linarith))
  nlinarith [mul_nonneg (show 0 ≤ x-4 by linarith) h2.le]

/-- Every finite uniform template yields squarefree witnesses for every sufficiently large N.
The exponent can be any positive constant strictly below log(card F)/k. -/
theorem template_squarefree_of_prime_count (estimate : ∀ {x : ℝ}, 1 < x →
    ((x-1)*log 2-log (x+2))/log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ))
    {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} (hs : 2 ≤ s) (F : Finset (Finset α)) (hk : 0 < k) (hq : 1 < F.card)
    (hu : ∀ E ∈ F, E.card = k) (hf : ¬ GcdBlocks.HasSunflower s F)
    {c : ℝ} (hc : 0 < c) (hcq : c < log (F.card : ℝ)/(k : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ A, Squarefree n) ∧ ¬ GcdBlocks.HasGcdSubset s A ∧
      (N : ℝ) ^ (c/log (log N)) ≤ (A.card : ℝ) := by
  classical
  let q : ℝ := log (F.card : ℝ)
  let v : ℝ := Fintype.card α
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hqpos : 0 < q := log_pos (by exact_mod_cast hq)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : c/q < 1/(k : ℝ) := by
    apply (div_lt_iff₀ hqpos).2
    simpa only [one_div_mul_eq_div] using hcq
  obtain ⟨a, ha₁, ha₂⟩ := exists_between ht
  have ha : 0 < a := (div_pos hc hqpos).trans ha₁
  have haq : c < a*q := (div_lt_iff₀ hqpos).1 ha₁
  have hka : (k:ℝ)*a < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hkpos).1 ha₂
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨D, hD⟩ := exists_gt (max (1:ℝ) (4*(v*a+1)/log 2))
  have hD1 : 1 < D := (le_max_left _ _).trans_lt hD
  have hDp : 0 < D := by linarith
  have hscale : 4*(v*a+1) ≤ D*log 2 :=
    ((div_lt_iff₀ h2).1 ((le_max_right _ _).trans_lt hD)).le
  have Lt : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ltend : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop := Real.tendsto_log_atTop.comp Lt
  have Dt : Tendsto (fun N : ℕ => D*log (N:ℝ)) atTop atTop := Lt.const_mul_atTop hDp
  filter_upwards [eventually_ge_atTop (2:ℕ), Lt.eventually_ge_atTop 2, ltend.eventually_ge_atTop 1,
    ltend.eventually_ge_atTop (log D), ltend.eventually_ge_atTop ((k:ℝ)*a*log D/(1-(k:ℝ)*a)),
    Dt.eventually (enough_primes estimate), Lt.eventually (log_slack (div_pos (sub_pos.mpr haq) hqpos))]
    with N hN hL hl hld hbudget hprimes hround
  let L : ℝ := log (N:ℝ)
  let l : ℝ := log L
  change 2 ≤ L at hL
  change 1 ≤ l at hl
  change log D ≤ l at hld
  change (k:ℝ)*a*log D/(1-(k:ℝ)*a) ≤ l at hbudget
  change (log 2/2)*(D*L)/log (D*L) ≤ (Nat.primeCounting ⌊D*L⌋₊ : ℝ) at hprimes
  change l ≤ (a*q-c)/q*L at hround
  have hLp : 0 < L := by linarith
  have hlp : 0 < l := by linarith
  have hlogDL : log (D*L) = l + log D := by simpa only [log_mul hDp.ne' hLp.ne'] using (add_comm (log D) l)
  have hlogpos : 0 < log (D*L) := by rw [hlogDL]; linarith [log_pos hD1]
  have hlen : 1 ≤ L/l := (one_le_div hlp).2 (by dsimp [l]; linarith [log_le_sub_one_of_pos hLp])
  let m : ℕ := ⌊a*L/l⌋₊
  have hm : (m:ℝ) ≤ a*L/l := Nat.floor_le (by positivity)
  have hm' : a*L/l < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hcount : (m:ℝ)*v+1 ≤ (Nat.primeCounting ⌊D*L⌋₊ : ℝ) := by
    calc
      _ ≤ (a*L/l)*v + L/l := add_le_add (mul_le_mul_of_nonneg_right hm hv) hlen
      _ = (v*a+1)*(L/l) := by ring
      _ ≤ (D*log 2/4)*(L/l) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hLp.le hlp.le)
      _ = ((log 2/2)*(D*L))/(2*l) := by ring
      _ ≤ ((log 2/2)*(D*L))/log (D*L) := by
        apply div_le_div_of_nonneg_left (by positivity) hlogpos
        linarith [hlogDL]
      _ ≤ _ := hprimes
  have hncount : m*Fintype.card α+1 ≤ Nat.primeCounting ⌊D*L⌋₊ := by
    dsimp [v] at hcount
    exact_mod_cast hcount
  let p := Nat.nth Nat.Prime (m*Fintype.card α-1)
  have hp : 0 < p := (Nat.prime_nth_prime _).pos
  have hp' : p ≤ ⌊D*L⌋₊ := by
    apply Nat.lt_succ_iff.mp
    apply Nat.nth_lt_of_lt_count
    change m*Fintype.card α-1 < Nat.primeCounting ⌊D*L⌋₊
    omega
  have hple : (p:ℝ) ≤ D*L := (Nat.cast_le.mpr hp').trans (Nat.floor_le (by positivity))
  have hbudget' : (k:ℝ)*a*(l+log D) ≤ l := by
    have := (div_le_iff₀ (sub_pos.mpr hka)).1 hbudget
    linarith only [this] 
  have hsize : (k:ℝ)*(m:ℝ)*(l+log D) ≤ L := by
    calc
      _ = ((k:ℝ)*(l+log D))*(m:ℝ) := by ring
      _ ≤ ((k:ℝ)*(l+log D))*(a*L/l) := mul_le_mul_of_nonneg_left hm
        (mul_nonneg hkpos.le (by linarith [log_pos hD1]))
      _ = (L/l)*((k:ℝ)*a*(l+log D)) := by ring
      _ ≤ (L/l)*l := mul_le_mul_of_nonneg_left hbudget' (by positivity)
      _ = L := div_mul_cancel₀ L hlp.ne'
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp
  have hpower : p^(k*m) ≤ N := by
    have hr : (p:ℝ)^(k*m) ≤ (N:ℝ) := by
      apply (log_le_log_iff (pow_pos hpp _) hNpos).1
      rw [log_pow, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left ((log_le_log hpp hple).trans_eq hlogDL) (by positivity)).trans hsize
    exact_mod_cast hr
  obtain ⟨A, hcard, hvals, hfree⟩ := GcdBlocks.template_bound hs F hu hf m
  refine ⟨A, ?_, fun n hn => (hvals n hn).1, hfree, ?_⟩
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hvals n hn).1.ne_zero,
      (hvals n hn).2.2.trans hpower⟩
  · have hfloor : a*L ≤ ((m:ℝ)+1)*l := ((div_lt_iff₀ hlp).1 hm').le
    have hs : l*q ≤ (a*q-c)*L := by
      calc
        l*q ≤ ((a*q-c)/q*L)*q := mul_le_mul_of_nonneg_right hround hqpos.le
        _ = (a*q-c)*L := by field_simp
    have hcoef : c*L ≤ (m:ℝ)*q*l := by
      nlinarith only [hs, mul_le_mul_of_nonneg_right hfloor hqpos.le]
    rw [hcard, Nat.cast_pow]
    apply (log_le_log_iff (Real.rpow_pos_of_pos hNpos _) (pow_pos (by positivity) _)).1
    rw [log_rpow hNpos, log_pow]
    change c/l*L ≤ (m:ℝ)*q
    calc
      _ = (c*L)/l := by ring
      _ ≤ _ := (div_le_iff₀ hlp).2 hcoef

end Erdos535
