import FirstCheckpointCover
import SparseTree
import SparseCells
import Mathlib.Data.Nat.Sqrt

/-! Product-only recovery on the interval of factor ratios from one to two. -/
namespace Antiprime.ConstructiveRecovery

open Antiprime.SparseTree
open Antiprime.FirstCheckpointCover (scan scan_complete)

/-- The cap used by the balanced product-only search. -/
def publicCap (N : ℕ) : ℕ := max 2 (N.sqrt/4 + 1)

theorem publicCap_bounds {N : ℕ} (h : 4 ≤ N) :
    2 ≤ publicCap N ∧ Real.sqrt (N:ℝ) < 4*publicCap N ∧ publicCap N < N := by
  have hn := Nat.lt_succ_sqrt' N
  have hmax : N.sqrt/4+1 ≤ publicCap N := le_max_right ..
  have hnat : N.sqrt+1 ≤ 4*publicCap N := by omega
  have hr : (N:ℝ) < ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast hn
  have hr' : Real.sqrt (N:ℝ) < (N.sqrt:ℝ)+1 := (Real.sqrt_lt (by positivity) (by positivity)).mpr hr
  have hf : (N.sqrt:ℝ)+1 ≤ 4*publicCap N := by exact_mod_cast hnat
  have sl := Nat.sqrt_le_self N
  refine ⟨le_max_left .., hr'.trans_le hf, ?_⟩
  unfold publicCap
  omega

/-- A small normalized endpoint error gives a proper factor in the scan. -/
theorem scan_of_normalized_bound {p q K : ℕ} {t : Cell} {rays : List Ray}
    (hp : 1<p) (hq : 1<q) (hk : 0<K) (capN : K<p*q)
    (cutoff : Real.sqrt ((p:ℝ)*q)≤4*K)
    (good : Cell.Good K t) (memL : t.lo∈rays) (memR : t.hi∈rays)
    (small : min ((Real.sqrt ((t.a:ℝ)*((p:ℝ)/q))-Real.sqrt t.b)^2)
      ((Real.sqrt ((t.c:ℝ)*((p:ℝ)/q))-Real.sqrt t.d)^2) / Real.sqrt ((p:ℝ)/q)
      < 1/(4*(K:ℝ))) :
    ∃ g, scan (p*q) rays=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  let r : ℝ := (p:ℝ)/q
  let u := (Real.sqrt ((t.a:ℝ)*r)-Real.sqrt t.b)^2
  let v := (Real.sqrt ((t.c:ℝ)*r)-Real.sqrt t.d)^2
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have kp : (0:ℝ)<4*K := by exact_mod_cast (show 0<4*K by omega)
  have rp : 0 < Real.sqrt r := by dsimp [r]; positivity
  have ident : (q:ℝ)*Real.sqrt r = Real.sqrt ((p:ℝ)*q) := by
    calc
      (q:ℝ)*Real.sqrt r = Real.sqrt ((q:ℝ)^2)*Real.sqrt r := by rw [Real.sqrt_sq qp.le]
      _ = Real.sqrt ((q:ℝ)^2*r) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = _ := by congr 1; dsimp [r]; field_simp
  change min u v / Real.sqrt r < 1/(4*(K:ℝ)) at small
  have limit : (q:ℝ)*min u v < 1 := calc
    (q:ℝ)*min u v < q*((1/(4*(K:ℝ)))*Real.sqrt r) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ rp).mp small) qp
    _ = (q*Real.sqrt r)/(4*K) := by ring
    _ ≤ 1 := by rw [ident]; exact (div_le_one kp).mpr cutoff
  rcases le_total u v with hl|hr
  · rw [min_eq_left hl] at limit
    apply scan_complete hp hq good.ha (good.ha.trans good.hb) (good.loCap.trans_lt capN) memL
    rw [FirstCheckpointCover.scale_excess qp]
    exact limit
  · rw [min_eq_right hr] at limit
    apply scan_complete hp hq good.hc (good.hc.trans good.hd) (good.hiCap.trans_lt capN) memR
    rw [FirstCheckpointCover.scale_excess qp]
    exact limit

def solve (N : ℕ) : Option ℕ := scan N (sparseMenu (publicCap N))

theorem solve_sound {N g : ℕ} (hit : solve N=some g) :
    1<g ∧ g<N ∧ g∣N := FirstCheckpointCover.scan_sound hit


/-- Once a cell has stopped, its two retained rays suffice for a product-only split. -/
theorem terminal_complete {p q K : ℕ} {t : Cell} {rays : List Ray}
    (hp : 1<p) (hq : 1<q) (hk : 0<K) (capN : K<p*q)
    (cutoff : Real.sqrt ((p:ℝ)*q)≤4*K)
    (good : Cell.Good K t) (target : t.Covers p q)
    (stop : K ≤ t.a*t.c*(t.a+t.c) ∨ K ≤ t.product)
    (memL : t.lo∈rays) (memR : t.hi∈rays) :
    ∃ g, scan (p*q) rays=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have lo : (t.b:ℝ) ≤ t.a*((p:ℝ)/q) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ qp).mpr (by exact_mod_cast target.1)
  have hi : (t.c:ℝ)*((p:ℝ)/q) ≤ t.d := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ qp).mpr (by exact_mod_cast target.2)
  apply scan_of_normalized_bound hp hq hk capN cutoff good memL memR
  exact SparseCells.terminal_bound good.ha good.hc good.hb good.hd hk good.det stop lo hi

/-- Every factorization N=pq with 1<q≤p≤2q is split by the actual public search. -/
theorem solve_complete {p q : ℕ} (hq : 1<q) (ord : q≤p) (balanced : p≤2*q) :
    ∃ g, solve (p*q)=some g ∧ 1<g ∧ g<p*q ∧ g∣p*q := by
  have hp : 1<p := hq.trans_le ord
  have hn : 4≤p*q := by nlinarith [Nat.mul_le_mul (show 2≤p by omega) (show 2≤q by omega)]
  obtain ⟨k2,cutoff,capN⟩ := publicCap_bounds hn
  have cut : Real.sqrt ((p:ℝ)*q) ≤ 4*publicCap (p*q) := by exact_mod_cast cutoff.le
  obtain ⟨t,_,good,target,stop,memL,memR⟩ := balanced_cover k2 ord balanced
  exact terminal_complete hp hq (by omega) capN cut good target stop memL memR

end Antiprime.ConstructiveRecovery
