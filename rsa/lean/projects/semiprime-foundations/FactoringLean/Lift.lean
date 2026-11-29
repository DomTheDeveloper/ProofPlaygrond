import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/-! A determinant obstruction for every 2048-bit public product, independent of factor labels. -/
namespace FactoringLean.Lift

/-- Sufficient condition for a strip around an estimated real slope to allow only the seed slope. -/
theorem unchanged {a b c d B : ℕ} {r E ε : ℚ} (hb : 0<b) (hd : d≤B)
    (hs : |r-(a:ℚ)/b| ≤ E) (hc : |(c:ℚ)-d*r| ≤ ε)
    (safe : (b:ℚ)*(ε+B*E)<1) : b*c=a*d := by
  have hbp : (0:ℚ)<b := by exact_mod_cast hb
  have hE := le_trans (abs_nonneg _) hs
  have hdist : |(b:ℚ)*c-a*d| ≤ (b:ℚ)*(ε+B*E) := calc
    _ = |(b:ℚ)*((c:ℚ)-d*r)+((b:ℚ)*d)*(r-(a:ℚ)/b)| := by congr 1; field_simp; ring
    _ ≤ |(b:ℚ)*((c:ℚ)-d*r)|+|((b:ℚ)*d)*(r-(a:ℚ)/b)| := abs_add_le ..
    _ ≤ (b:ℚ)*ε+((b:ℚ)*B)*E := by
      rw [abs_mul,abs_mul,abs_of_pos hbp,abs_of_nonneg (by positivity : (0:ℚ)≤b*d)]
      exact add_le_add (mul_le_mul_of_nonneg_left hc hbp.le)
        (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hbp.le) hs
          (abs_nonneg _) (by positivity))
    _ = _ := by ring
  have hi : |((b*c : ℕ):ℤ)-((a*d : ℕ):ℤ)|<1 := by exact_mod_cast (lt_of_le_of_lt hdist safe)
  have := abs_lt.mp hi
  omega

/-- The only ordinary-size information used is that x is within one of √(N/s) and y
is within H of N/x. Any product-residue class with this rounding guarantee is covered. -/
theorem rounding_error {N s x y H : ℚ} (hx : 2≤x) (hs₁ : 1≤s) (hs₂ : s≤2)
    (hl : s*(x-1)^2≤N) (hu : N≤s*(x+1)^2) (hy : |y*x-N|≤H*x) :
    |y/x-s| ≤ (5+H)/x := by
  have hxpos : 0<x := by linarith
  have hNs : |N-s*x^2|≤5*x := by
    rw [abs_le]
    constructor
    · nlinarith only [hl,hs₁,hx,mul_nonneg (show 0≤2-s by linarith) (show 0≤2*x by linarith)]
    · nlinarith only [hu,hx,mul_nonneg (show 0≤2-s by linarith) (show 0≤2*x+1 by linarith)]
  have hraw : |y*x-s*x^2|≤(5+H)*x := calc
    _ = |(y*x-N)+(N-s*x^2)| := by congr 1; ring
    _ ≤ |y*x-N|+|N-s*x^2| := abs_add_le ..
    _ ≤ _ := by linarith only [hy,hNs]
  have he : y/x-s = (y*x-s*x^2)/x^2 := by field_simp
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hxpos),div_le_div_iff₀ (sq_pos_of_pos hxpos) hxpos]
  nlinarith only [mul_le_mul_of_nonneg_right hraw hxpos.le]

private theorem ordered_error {s z E : ℚ} (hseed : 1≤s) (hclose : |z-s|≤E) (ht : E<1/2) :
    |max z (1/z)-s|≤2*E := by
  have he := le_trans (abs_nonneg _) hclose
  obtain ⟨hl,hu⟩ := abs_le.mp hclose
  have hz : 0<z := by linarith
  by_cases h : 1≤z
  · have hsq : 1≤z*z := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤z+1 by linarith)]
    rw [max_eq_left ((div_le_iff₀ hz).2 hsq)]
    linarith only [hclose,he]
  · have h' : z≤1 := by linarith
    have hzi : 1≤1/z := (le_div_iff₀ hz).2 (by linarith)
    rw [max_eq_right (h'.trans hzi), abs_le]
    have hinv : 1/z ≤ 1+2*(1-z) := by
      apply (div_le_iff₀ hz).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (show 0≤2*z-1 by linarith)]
    constructor <;> linarith

/-- Dimension bounds for every 2048-bit N with the standard sixth-root parameter.
For the chosen odd x, N ≤ 2 (x+1)^2 follows from upper rounding and a/b ≤ 2. -/
theorem dimensions {N Q B x : ℕ} (hn : 2^2047≤N) (hn' : N<2^2048)
    (hq : (2*Q)^6≤N) (hq' : N<(2*(Q+1))^6) (hB : B^2≤2*Q^2) (hx : N≤2*(x+1)^2) :
    2^340 ≤ Q+1 ∧ B ≤ 2^341 ∧ 2^1023-1 ≤ x := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hh.le) 6
    have hc : (2*(2^340))^6 < 2^2047 := by decide
    omega
  · by_contra! hh
    have h := Nat.pow_le_pow_left hB 3
    have h' := Nat.pow_le_pow_left hh.le 6
    have hs : 8*B^6 ≤ (2*Q)^6 := by nlinarith only [h]
    have hc : 2^2048 ≤ 8*(2^341)^6 := by decide
    omega
  · by_contra! hh
    have h : x+1 < 2^1023 := by omega
    have hm := Nat.pow_lt_pow_left h (by decide : 2≠0)
    have hc : 2*(2^1023)^2=2^2047 := by decide
    omega

/-- At levels j ≤ 676 the displacement is at most H = 2^675. This is uniform over all
seeds with denominator ≤ 63, all candidates in the strip, and all 2048-bit products. -/
theorem no_escape_676 {N Q B a b c d x : ℕ} {y : ℚ} (hn : 2^2047≤N) (hn' : N<2^2048)
    (hq : (2*Q)^6≤N) (hq' : N<(2*(Q+1))^6) (hB : B^2≤2*Q^2) (hd : d≤B)
    (hb : 0<b) (hb' : b≤63) (ha : b≤a) (ha' : a≤2*b)
    (hxlo : (a:ℚ)/b*((x:ℚ)-1)^2≤N) (hxhi : (N:ℚ)≤(a:ℚ)/b*((x:ℚ)+1)^2)
    (hy : |y*x-N|≤2^675*(x:ℚ))
    (hit : |(c:ℚ)-d*max (y/x) (1/(y/x))| ≤ 3/(2*((Q:ℚ)+1))) : b*c=a*d := by
  let s := (a:ℚ)/b
  have hbr : (0:ℚ)<b := by exact_mod_cast hb
  have hs₁ : 1≤s := (le_div_iff₀ hbr).2 (by simpa using (show (b:ℚ)≤a by exact_mod_cast ha))
  have hs₂ : s≤2 := (div_le_iff₀ hbr).2 (by exact_mod_cast ha')
  have hx : N≤2*(x+1)^2 := by
    have hh := hxhi.trans (mul_le_mul_of_nonneg_right hs₂ (sq_nonneg ((x:ℚ)+1)))
    exact_mod_cast hh
  obtain ⟨hl,hD,hxX⟩ := dimensions hn hn' hq hq' hB hx
  have hLr : (2:ℚ)^340 ≤ Q+1 := by exact_mod_cast hl
  have hDr : (B:ℚ)≤2^341 := by exact_mod_cast hD
  have hXr : (2:ℚ)^1023-1 ≤ x := by
    have hplus : (2:ℚ)^1023 ≤ x+1 := by exact_mod_cast (show (2:ℕ)^1023≤x+1 by omega)
    linarith only [hplus]
  have h2 : (2:ℚ)≤x := le_trans (by norm_num) hXr
  have hxr : 0<(x:ℚ) := by linarith
  let η := (5+(2:ℚ)^675)/x
  let M := (5+(2:ℚ)^675)/(2^1023-1)
  have hη : η≤M := div_le_div_of_nonneg_left (by positivity) (by norm_num) hXr
  have hM : M<1/2 := by norm_num [M]
  have hround : |y/x-s|≤η := rounding_error h2 hs₁ hs₂ hxlo hxhi hy
  apply unchanged hb hd (ordered_error hs₁ hround (hη.trans_lt hM)) hit
  have hε : (3:ℚ)/(2*((Q:ℚ)+1))≤3/(2*2^340) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hLr])
  have hbr' : (b:ℚ)≤63 := by exact_mod_cast hb'
  have hη₀ : 0≤η := by dsimp [η]; positivity
  calc
    _ ≤ 63*(3/(2*2^340) + 2^341*(2*M)) := by gcongr
    _ < 1 := by norm_num [M]

end FactoringLean.Lift
