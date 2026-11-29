import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Agreement

set_option maxHeartbeats 900000

/-- A CRT lift of zero modulo N and R modulo M, via a Bézout identity. -/
theorem lift_exists {N M : ℤ} (h : IsCoprime N M) (R : ℤ) :
    ∃ K : ℤ, N ∣ K ∧ M ∣ K-R := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨R*a*N,⟨R*a,by ring⟩,⟨-R*b,?_⟩⟩
  nlinarith only [congrArg (fun t : ℤ => R*t) hab]

theorem gcd_shift {m x y : ℤ} (h : m ∣ x-y) : Int.gcd m x = Int.gcd m y := by
  obtain ⟨k,hk⟩ := h
  have hxy : x=y+k*m := by rw [mul_comm k m]; omega
  rw [hxy, Int.gcd_add_mul_right_right]

/-- The gcd with the public lifted modulus factors exactly, for every integer x. -/
theorem public_gcd {N M : ℕ} (h : N.Coprime M) {K R : ℤ}
    (hn : (N:ℤ) ∣ K) (hm : (M:ℤ) ∣ K-R) (x : ℤ) :
    Int.gcd ((N*M:ℕ):ℤ) (x-K) = Int.gcd (N:ℤ) x * Int.gcd (M:ℤ) (x-R) := by
  have hx : (N:ℤ) ∣ (x-K)-x := by simpa using dvd_neg.mpr hn
  have hy : (M:ℤ) ∣ (x-K)-(x-R) := by
    convert dvd_neg.mpr hm using 1; ring
  calc
    Int.gcd ((N*M:ℕ):ℤ) (x-K) = Nat.gcd (x-K).natAbs (N*M) := by
      change Nat.gcd (N*M) (x-K).natAbs = _
      exact Nat.gcd_comm ..
    _ = Nat.gcd (x-K).natAbs N * Nat.gcd (x-K).natAbs M := h.gcd_mul _
    _ = Int.gcd (N:ℤ) (x-K) * Int.gcd (M:ℤ) (x-K) := by simp [Int.gcd, Nat.gcd_comm]
    _ = _ := by rw [gcd_shift hx,gcd_shift hy]

/-- At a factor p the N component of the gcd is exactly p. -/
theorem factor_gcd {N M p : ℕ} (h : N.Coprime M) (hp : p ∣ N) {K R : ℤ}
    (hn : (N:ℤ) ∣ K) (hm : (M:ℤ) ∣ K-R) :
    Int.gcd ((N*M:ℕ):ℤ) ((p:ℤ)-K) = p * Int.gcd (M:ℤ) ((p:ℤ)-R) := by
  rw [public_gcd h hn hm]
  change Nat.gcd N p * _ = _
  rw [Nat.gcd_eq_right hp]

/-- A nonzero residue digit shared with a quadratic direction obeys the linear
    equation in the actual factors, even if the procedure selecting the direction is arbitrary. -/
theorem direction_bound {m d p q u v e r : ℤ} (hd : d ∣ m) (hc : IsCoprime d p)
    (ha : r ≡ p [ZMOD d]) (hr : m ∣ u*r^2-e*r-v*(p*q)) :
    d ∣ u*p-v*q-e := by
  have he : u*r^2-e*r-v*(p*q) ≡ u*p^2-e*p-v*(p*q) [ZMOD d] :=
    (((ha.pow 2).mul_left u).sub (ha.mul_left e)).sub_right _
  have hz := (Int.modEq_zero_iff_dvd.mpr (hd.trans hr))
  have h := Int.modEq_zero_iff_dvd.mp (he.symm.trans hz)
  apply hc.dvd_of_dvd_mul_left
  convert h using 1; ring

/-- Equal unit classes for the factors erase even the first digit for slope 2 mod ell. -/
theorem diagonal_exclusion {ell p q c : ℤ} (hunit : ¬ell ∣ p)
    (hpq : q ≡ p [ZMOD ell]) (hc : c ≡ 2 [ZMOD ell]) : ¬ell ∣ p-c*q := by
  intro hd
  have hr := (Int.ModEq.refl p).sub (hc.mul hpq)
  have hv := Int.modEq_zero_iff_dvd.mp (hr.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  apply hunit
  rw [show p-2*p = -p by ring] at hv
  exact dvd_neg.mp hv

structure Cubic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving Repr

def Cubic.eval (f : Cubic) (t : ℤ) := f.c0+f.c1*t+f.c2*t^2+f.c3*t^3

def Cubic.weight (f : Cubic) (X : ℤ) := |f.c0|+|f.c1| * X+|f.c2| * X^2+|f.c3| * X^3

/-- Integer coefficients of a linear combination of the four reconstruction polynomials. -/
def row (Z S a b c d : ℤ) : Cubic :=
  ⟨a*Z^2-b*Z*S+c*S^2, b*Z-2*c*S+d*S^2, c-2*d*S, d⟩

theorem row_eval (Z S a b c d t : ℤ) : (row Z S a b c d).eval t =
    a*Z^2+b*Z*(t-S)+c*(t-S)^2+d*t*(t-S)^2 := by unfold Cubic.eval row; ring

theorem row_divisibility {B Z S t : ℤ} (hZ : B ∣ Z) (ht : B ∣ t-S) (a b c d : ℤ) :
    B^2 ∣ (row Z S a b c d).eval t := by
  obtain ⟨u,hu⟩ := hZ
  obtain ⟨v,hv⟩ := ht
  refine ⟨a*u^2+b*u*v+c*v^2+d*t*v^2,?_⟩
  rw [row_eval,hu,hv]; ring

theorem eval_bound (f : Cubic) {X t : ℤ} (ht : |t|≤X) : |f.eval t| ≤ f.weight X := by
  have h₂ : |t|^2≤X^2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₃ : |t|^3≤X^3 := pow_le_pow_left₀ (abs_nonneg _) ht 3
  calc
    |f.eval t| ≤ (|f.c0|+|f.c1*t|)+|f.c2*t^2|+|f.c3*t^3| := by
      unfold Cubic.eval
      calc
        _ ≤ |f.c0+f.c1*t+f.c2*t^2| + |f.c3*t^3| := abs_add_le _ _
        _ ≤ (|f.c0+f.c1*t|+|f.c2*t^2|)+|f.c3*t^3| := add_le_add_left (abs_add_le _ _) _
        _ ≤ _ := add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
    _ ≤ f.weight X := by
      simp only [abs_mul, abs_pow, Cubic.weight]
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))) (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))

/-- This checks the short row returned by any lattice reduction. -/
theorem short_row_root {B Z S t X a b c d : ℤ} (hZ : B ∣ Z) (ht : B ∣ t-S)
    (hw : |t|≤X) (hs : (row Z S a b c d).weight X < B^2) :
    (row Z S a b c d).eval t = 0 := by
  let y := (row Z S a b c d).eval t
  have hy : |y| < B^2 := (eval_bound _ hw).trans_lt hs
  have hd : B^2 ∣ y := row_divisibility hZ ht a b c d
  by_cases h : 0≤y
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h ((le_abs_self _).trans_lt hy) hd
  · have hh : -y=0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega)
        ((neg_le_abs _).trans_lt hy) (dvd_neg.mpr hd)
    change y=0
    omega

/-- The rank-four determinant and the standard LLL first-vector estimate imply
    the short-row hypothesis. The LLL estimate is an explicit input here. -/
theorem from_lll_estimate {Z X B w : ℕ} (hl : w^4 ≤ 128*X^6*Z^3)
    (hg : 128*X^6*Z^3 < B^8) : w < B^2 := by
  by_contra! h
  have hh := Nat.pow_le_pow_left h 4
  have he : (B^2)^4=B^8 := by ring
  omega

/-- The entire certificate implication for an arbitrary public center and interval. -/
theorem reconstruction_at_factor {N M p : ℕ} (h : N.Coprime M) (hp : p ∣ N)
    {K R C X a b c d : ℤ} (hn : (N:ℤ) ∣ K) (hm : (M:ℤ) ∣ K-R)
    (hw : |(p:ℤ)-C| ≤ X)
    (hs : (row ((N*M:ℕ):ℤ) (K-C) a b c d).weight X <
      ((p * Int.gcd (M:ℤ) ((p:ℤ)-R) : ℕ) : ℤ)^2) :
    (row ((N*M:ℕ):ℤ) (K-C) a b c d).eval ((p:ℤ)-C) = 0 := by
  rw [← factor_gcd h hp hn hm] at hs
  exact short_row_root (Int.gcd_dvd_left _ _) (by
    rw [show (p:ℤ)-C-(K-C)=(p:ℤ)-K by ring]
    exact Int.gcd_dvd_right _ _) hw hs

/-- The exponent arithmetic underlying power-of-N and polynomial-in-bit-length comparisons. -/
theorem binary_budget (n a k b : ℕ) :
    (2^n : ℕ)^a ≤ (2^k)^b ↔ n*a ≤ k*b := by
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_iff_right (by decide)

/-- Squaring translates the rational factor-ratio interval into the integer size window. -/
theorem ratio_window (p q d i : ℤ) (hp : 0 < p) :
    ((d+i)*p ≤ d*q ∧ d*q ≤ (d+i+1)*p) ↔
    ((d+i)*p^2 ≤ d*(p*q) ∧ d*(p*q) ≤ (d+i+1)*p^2) := by
  rw [show (d+i)*p^2 = p*((d+i)*p) by ring, show d*(p*q) = p*(d*q) by ring,
    show (d+i+1)*p^2 = p*((d+i+1)*p) by ring]
  simp [hp]

/-- Any usable modulus is at least its correct part. This gives an upper limit on
    the radius for which the four-dimensional sufficient condition can hold. -/
theorem ideal_radius {X N M p D U : ℕ} (hm : D≤M) (hu : D≤U)
    (hg : 128*X^6*(N*M)^3 < (p*D)^8) : 128*X^6*N^3 < p^8*U^5 := by
  have hleft : (128*X^6*N^3)*D^3 ≤ 128*X^6*(N*M)^3 := by
    calc _ = 128*X^6*(N*D)^3 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left N hm) 3)
  have hright : (p*D)^8=(p^8*D^5)*D^3 := by ring
  rw [hright] at hg
  exact (Nat.lt_of_mul_lt_mul_right (hleft.trans_lt hg)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 5))

theorem impossible_at_radius {p pMax X0 X N M D U : ℕ}
    (hp : p≤pMax) (hx : X0≤X) (hm : D≤M) (hu : D≤U)
    (cert : pMax^8*U^5 ≤ 128*X0^6*N^3) : ¬128*X^6*(N*M)^3 < (p*D)^8 := by
  intro h
  have h1 := ideal_radius hm hu h
  have h2 := Nat.mul_le_mul_right (U^5) (Nat.pow_le_pow_left hp 8)
  have h3 := Nat.mul_le_mul_right (N^3) (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hx 6))
  omega

end Agreement
