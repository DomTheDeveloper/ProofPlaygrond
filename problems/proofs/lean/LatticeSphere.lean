import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact binary valuations of cubic-lattice sphere counts (OEIS A035607).
The array was contributed by N. J. A. Sloane. Proof and formalization:
@DomTheDeveloper with Codex. -/
namespace LatticeSphere
open PowerSeries Finset
private abbrev S := PowerSeries ℤ
private def geom : S := mk 1
private noncomputable def axis : S := 1 + 2 * (geom * X)

/-- Coefficient counting integer vectors of dimension h and ℓ¹-norm d.
Each coordinate has one choice of absolute value zero and two of each positive size. -/
noncomputable def sphere (h d : ℕ) : ℤ := coeff d (axis ^ h)

private theorem zero_radius (h : ℕ) : sphere h 0 = 1 := by
  simp [sphere, axis, coeff_zero_eq_constantCoeff]

private theorem term (j d : ℕ) :
    coeff (d+1) ((2 * (geom * X) : S) ^ (j+1)) =
    2^(j+1) * (d.choose j : ℤ) := by
  rw [mul_pow, mul_pow]
  have H : (2 : S)^(j+1) = ((2^(j+1) : ℕ) : S) := by norm_cast
  rw [H, coeff_natCast_mul]
  push_cast
  rw [coeff_mul_X_pow', geom, mk_one_pow_eq_mk_choose_add]
  split_ifs with h
  · rw [coeff_mk]
    rw [show j + (d + 1 - (j + 1)) = d by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < j)]
    simp

private theorem expansion (h d : ℕ) :
    sphere h (d+1) = ∑ j ∈ range h, 2^(j+1) * (d.choose j : ℤ) * (h.choose (j+1) : ℤ) := by
  rw [sphere, axis, add_comm (1 : S), add_pow, map_sum, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    coeff_one, Nat.succ_ne_zero, ite_false, add_zero, coeff_mul_natCast, term]

private theorem symmetry (h d : ℕ) :
    (d+1 : ℤ) * sphere (h+1) (d+1) = (h+1 : ℤ) * sphere (d+1) (h+1) := by
  have hf (x y : ℕ) :
      (y+1 : ℤ) * sphere (x+1) (y+1) =
        ∑ j ∈ range (min x y + 1), 2^(j+1) * ((x+1).choose (j+1) : ℤ) *
          ((y+1).choose (j+1) : ℤ) * (j+1) := by
    rw [expansion, Finset.mul_sum]
    symm
    calc
      _ = ∑ j ∈ range (min x y + 1), (y+1 : ℤ) *
            (2^(j+1) * (y.choose j : ℤ) * ((x+1).choose (j+1) : ℤ)) := by
        apply sum_congr rfl
        intro j _
        have E : (y+1 : ℤ) * (y.choose j : ℤ) = ((y+1).choose (j+1) : ℤ) * (j+1) := by
          exact_mod_cast Nat.add_one_mul_choose_eq y j
        linear_combination -(2^(j+1) * ((x+1).choose (j+1) : ℤ)) * E
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro j hj hn
        simp only [mem_range] at hj hn
        simp [Nat.choose_eq_zero_of_lt (show y < j by omega)]
  rw [hf, hf, min_comm d h]
  apply sum_congr rfl
  intros
  ring

private theorem reciprocal : rescale (-1 : ℤ) axis * axis = 1 := by
  have Hg := mk_one_mul_one_sub_eq_one ℤ
  change geom * (1 - X) = 1 at Hg
  have Hn := congrArg (rescale (-1 : ℤ)) Hg
  simp only [map_mul, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] at Hn
  have E : axis = geom * (1 + X) := by
    dsimp only [axis]
    linear_combination -Hg
  rw [E, map_mul, map_add, map_one, rescale_neg_one_X]
  rw [show (1 + -(X : S)) = 1 - X by ring]
  calc
    _ = (rescale (-1 : ℤ) geom * (1 + X)) * (geom * (1-X)) := by ring
    _ = 1 := by rw [Hn, Hg, one_mul]

private theorem even_sum (f : ℕ → ℤ) (v : ℕ) :
    ∑ i ∈ range (2*v), (1 + (-1 : ℤ)^i)*f i = 2 * ∑ i ∈ range v, f (2*i) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [pow_succ, pow_mul]
    norm_num
    ring

private theorem double (h v : ℕ) :
    sphere (2*h) (2*(v+1)) = 4*sphere h (2*(v+1)) +
      2*∑ i ∈ range v, sphere h (2*(i+1))*sphere h (2*(v-i)) := by
  let d := 2*(v+1)
  let f (i : ℕ) := sphere h i * sphere h (d-i)
  have A : sphere (2*h) d = ∑ i ∈ range (d+1), f i := by
    rw [sphere, two_mul, pow_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have B : (∑ i ∈ range (d+1), (-1 : ℤ)^i*f i) = 0 := by
    have H : rescale (-1 : ℤ) (axis^h) * axis^h = 1 := by
      rw [map_pow, ← mul_pow, reciprocal, one_pow]
    have E := congrArg (coeff d) H
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
      ite_eq_right (show d ≠ 0 by dsimp [d]; omega)] at E
    simpa only [coeff_rescale, f, sphere, mul_assoc] using E
  have ab : sphere (2*h) d = ∑ i ∈ range (d+1), (1+(-1 : ℤ)^i)*f i := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, B, add_zero, A]
  rw [show 2*(v+1) = d from rfl, ab, sum_range_succ, even_sum f (v+1), sum_range_succ']
  have E (i : ℕ) : d - 2*(i+1) = 2*(v-i) := by dsimp [d]; omega
  simp only [f, d, E, Nat.sub_self, Nat.sub_zero, Nat.mul_zero, zero_radius, mul_one, one_mul,
    pow_mul, neg_one_sq, one_pow]
  ring

private abbrev V (n : ℕ) := padicValNat 2 n
private abbrev Exact (e : ℕ) (z : ℤ) := z ≠ 0 ∧ padicValInt 2 z = e

private theorem exact_iff (e : ℕ) (z : ℤ) :
    Exact e z ↔ (2 : ℤ)^e ∣ z ∧ ¬ (2 : ℤ)^(e+1) ∣ z := by
  have A := padicValInt_dvd_iff (p := 2) e z
  have B := padicValInt_dvd_iff (p := 2) (e+1) z
  simp only [Nat.cast_ofNat] at A B
  rw [A, B]
  dsimp [Exact]
  omega

private theorem exact_add {e : ℕ} {z w : ℤ} (hz : Exact e z)
    (hw : (2 : ℤ)^(e+1) ∣ w) : Exact e (z+w) := by
  rw [exact_iff] at hz ⊢
  exact ⟨dvd_add hz.1 ((pow_dvd_pow 2 (by omega : e ≤ e+1)).trans hw),
    fun h => hz.2 ((dvd_add_left hw).mp h)⟩

private theorem odd_dim {h d : ℕ} (hh : Odd h) (hd : 0 < d) : Exact 1 (sphere h d) := by
  obtain ⟨h, rfl⟩ := hh
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [expansion, sum_range_succ']
  rw [add_comm (∑ j ∈ range (2*h), _)]
  apply exact_add
  · rw [exact_iff]
    simp
    omega
  · apply Finset.dvd_sum
    intro j _
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow 2 (by omega)

private theorem odd_dim_mod {h d : ℕ} (hh : Odd h) (hd : 0 < d) :
    sphere h d % 4 = 2 := by
  have E := (exact_iff ..).mp (odd_dim hh hd)
  norm_num at E
  omega

private theorem double_base {h v : ℕ} (hh : Odd h) (hv : Even v) :
    Exact 3 (sphere (2*h) (2*(v+1))) := by
  rw [double]
  have E := odd_dim_mod hh (by omega : 0 < 2*(v+1))
  apply exact_add
  · rw [exact_iff]; norm_num; omega
  · let f (i : ℕ) := sphere h (2*(i+1)) * sphere h (2*(v-i))
    have K : ∀ i < v, f i % 8 = 4 := by
      intro i hi
      have A := odd_dim_mod hh (by omega : 0 < 2*(i+1))
      have B := odd_dim_mod hh (by omega : 0 < 2*(v-i))
      dsimp [f]
      have X : ∃ a, sphere h (2*(i+1)) = 4*a+2 := ⟨sphere h (2*(i+1)) / 4, by omega⟩
      have Y : ∃ b, sphere h (2*(v-i)) = 4*b+2 := ⟨sphere h (2*(v-i)) / 4, by omega⟩
      obtain ⟨a, ha⟩ := X
      obtain ⟨b, hb⟩ := Y
      rw [ha, hb]
      rw [show (4*a+2)*(4*b+2) = 8*(2*a*b+a+b)+4 by ring]
      simp
    have T : (8 : ℤ) ∣ ∑ i ∈ range v, (f i - 4) := by
      apply dvd_sum
      intro i hi
      have := K i (mem_range.mp hi)
      omega
    rw [Finset.sum_sub_distrib] at T
    simp at T
    change (2 : ℤ)^(3+1) ∣ 2 * ∑ i ∈ range v, f i
    obtain ⟨k, hk⟩ := hv
    have hk' : (v : ℤ) = k+k := by exact_mod_cast hk
    norm_num
    omega

private theorem val_double {n : ℕ} (hn : n ≠ 0) : V (2*n) = V n + 1 := by
  dsimp only [V]
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn]
  have : padicValNat 2 2 = 1 := padicValNat_self
  omega

private theorem val_pos {n : ℕ} (hn : 0 < n) (he : Even n) : 1 ≤ V n := by
  dsimp only [V]
  have := (dvd_iff_padicValNat_ne_zero (p := 2) hn.ne').mp he.two_dvd
  omega

private theorem four_shift {z : ℤ} {e : ℕ} (H : Exact e z) : Exact (e+2) (4*z) := by
  refine ⟨mul_ne_zero (by decide) H.1, ?_⟩
  rw [padicValInt.mul (by decide) H.1, H.2]
  have E : padicValInt 2 4 = 2 := by
    change padicValNat 2 (2*2) = 2
    rw [padicValNat.mul (by decide) (by decide), padicValNat_self]
  omega

private abbrev Claim (h d : ℕ) := Exact (2 * V h + V d) (sphere h d)

private theorem oriented {h d : ℕ} (hh : 0 < h) (hd : 0 < d) (eh : Even h) (ed : Even d)
    (order : V d ≤ V h)
    (ih : ∀ a b, a+b < h+d → 0 < a → 0 < b → Even a → Even b → Claim a b) :
    Claim h d := by
  obtain ⟨m, hm⟩ := eh
  obtain ⟨w, hw⟩ := ed
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  have hm' : h = 2*m := by omega
  have hw' : d = 2*(v+1) := by omega
  subst h
  subst d
  simp only [← two_mul, Nat.succ_eq_add_one] at *
  have hmpos : 0 < m := by omega
  have vh := val_double hmpos.ne'
  have vd : V (2*(v+1)) = V (v+1)+1 := val_double (by omega)
  dsimp only [Claim]
  by_cases em : Even m
  · have base := ih m (2*(v+1)) (by omega) hmpos (by omega) em (by exact even_two_mul _)
    have step := four_shift base
    rw [double, show 2*V (2*m) + V (2*(v+1)) = (2*V m + V (2*(v+1)))+2 by omega]
    apply exact_add step
    let k := 2*V m+1
    have minv := val_pos hmpos em
    have bound (j : ℕ) (hj : 0 < j) (jl : j ≤ v+1) : (2 : ℤ)^k ∣ sphere m (2*j) := by
      have H := ih m (2*j) (by omega) hmpos (by omega) em (even_two_mul _)
      have J := val_double hj.ne'
      exact (pow_dvd_pow 2 (by dsimp [k]; omega : k ≤ 2*V m+V (2*j))).trans
        (((exact_iff ..).mp H).1)
    have T : (2 : ℤ)^(k+k) ∣ ∑ i ∈ range v, sphere m (2*(i+1))*sphere m (2*(v-i)) := by
      rw [pow_add]
      apply dvd_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact mul_dvd_mul (bound (i+1) (by omega) (by omega)) (bound (v-i) (by omega) (by omega))
    have U := mul_dvd_mul_left (2 : ℤ) T
    rw [← pow_succ'] at U
    exact (pow_dvd_pow 2 (by dsimp [k]; omega : 2*V m+V (2*(v+1))+2+1 ≤ k+k+1)).trans U
  · have om : Odd m := Nat.not_even_iff_odd.mp em
    have vm : V m = 0 := padicValNat.eq_zero_of_not_dvd (fun H => em (even_iff_two_dvd.mpr H))
    have vv : V (v+1) = 0 := by omega
    have ov : Odd (v+1) := Nat.not_even_iff_odd.mp (fun H => by
      have : 1 ≤ V (v+1) := val_pos (by omega) H
      omega)
    have ev : Even v := by
      obtain ⟨k, hk⟩ := ov
      exact ⟨k, by omega⟩
    rw [show 2*V (2*m) + V (2*(v+1)) = 3 by omega]
    exact double_base om ev

/-- For even positive dimension and distance the exact valuation is twice the
dimension valuation plus the distance valuation. -/
theorem even_even {h d : ℕ} (hh : 0 < h) (hd : 0 < d) (eh : Even h) (ed : Even d) :
    sphere h d ≠ 0 ∧ padicValInt 2 (sphere h d) = 2 * padicValNat 2 h + padicValNat 2 d := by
  suffices H : ∀ N h d : ℕ, h+d = N → 0 < h → 0 < d → Even h → Even d → Claim h d by
    exact H _ h d rfl hh hd eh ed
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro h d hn hh hd eh ed
    have lower (a b : ℕ) (hs : a+b < N) := ih (a+b) hs a b rfl
    by_cases ord : V d ≤ V h
    · exact oriented hh hd eh ed ord (by rwa [hn])
    have T := oriented hd hh ed eh (by omega) (by rwa [Nat.add_comm d h, hn])
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have eqn := symmetry a b
    have ca : (a : ℤ)+1 ≠ 0 := by omega
    have cb : (b : ℤ)+1 ≠ 0 := by omega
    have nz : sphere (a+1) (b+1) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at eqn
      exact (mul_ne_zero ca T.1) eqn.symm
    refine ⟨nz, ?_⟩
    have va := congrArg (padicValInt 2) eqn
    rw [padicValInt.mul cb nz, padicValInt.mul ca T.1, T.2] at va
    change padicValInt 2 ((b+1 : ℕ) : ℤ) + _ = padicValInt 2 ((a+1 : ℕ) : ℤ) + _ at va
    simp only [padicValInt.of_nat] at va
    simp only [V, Nat.succ_eq_add_one] at *
    omega

/-- Exact valuation in every positive dimension and at every positive radius. -/
theorem valuation {h d : ℕ} (hh : 0 < h) (hd : 0 < d) :
    sphere h d ≠ 0 ∧ padicValInt 2 (sphere h d) =
      if Odd h then 1 else if Odd d then 1 + padicValNat 2 h
      else 2 * padicValNat 2 h + padicValNat 2 d := by
  split_ifs with oh od
  · exact odd_dim oh hd
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have T := odd_dim od hh
    have eqn := symmetry a b
    have ca : (a : ℤ)+1 ≠ 0 := by omega
    have cb : (b : ℤ)+1 ≠ 0 := by omega
    have nz : sphere (a+1) (b+1) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at eqn
      exact (mul_ne_zero ca T.1) eqn.symm
    refine ⟨nz, ?_⟩
    have va := congrArg (padicValInt 2) eqn
    rw [padicValInt.mul cb nz, padicValInt.mul ca T.1, T.2] at va
    change padicValInt 2 ((b+1 : ℕ) : ℤ) + _ = padicValInt 2 ((a+1 : ℕ) : ℤ) + _ at va
    simp only [padicValInt.of_nat] at va
    have vb : V (b+1) = 0 := padicValNat.eq_zero_of_not_dvd (fun H =>
      (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr H))
    simp only [V, Nat.succ_eq_add_one] at *
    omega
  · exact even_even hh hd (Nat.not_odd_iff_even.mp oh) (Nat.not_odd_iff_even.mp od)

#print axioms valuation
end LatticeSphere
