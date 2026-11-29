module

public import Mathlib.Algebra.Ring.Int.Parity
public import SawtoothRegulator.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace SawtoothRegulator

def fieldDiscriminant (n : ℕ) : ℕ := if n % 4 = 1 then n else 4*n

noncomputable def lProduct (D L₁ : ℝ) : ℝ := Real.sqrt D / 2 * L₁

theorem four_radicand (n L₁ : ℝ) : lProduct (4*n) L₁=Real.sqrt n*L₁ := by
  unfold lProduct
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  rw [show Real.sqrt 4=2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  ring

/-- Specialize Mathlib's Dedekind residue formula. The equality with the desired
Dirichlet L-value is an explicit hypothesis; the field invariants have their actual types. -/
theorem class_number_formula (K : Type*) [Field K] [NumberField K] (D L₁ : ℝ)
    (realPlaces : NumberField.InfinitePlace.nrRealPlaces K = 2)
    (complexPlaces : NumberField.InfinitePlace.nrComplexPlaces K = 0)
    (torsion : NumberField.Units.torsionOrder K = 2)
    (disc : |(NumberField.discr K : ℝ)| = D) (positive : 0<D)
    (factorization : NumberField.dedekindZeta_residue K=L₁) :
    (NumberField.classNumber K:ℝ)*NumberField.Units.regulator K = lProduct D L₁ := by
  rw [NumberField.dedekindZeta_residue_def,realPlaces,complexPlaces,torsion,disc] at factorization
  unfold lProduct
  have hr := Real.sqrt_pos.2 positive
  norm_num at factorization
  field_simp at factorization
  nlinarith

/-- Strict separation is indispensable: a nonzero integer multiple has magnitude at least R. -/
theorem regulator_gap (h m a b : ℤ) (R : ℝ) (hR : 0<R)
    (tight : |(a:ℝ)*(h*R)-(b:ℝ)*(m*R)| < R) :
    a*h=b*m ∧ (a:ℝ)*(h*R)=(b:ℝ)*(m*R) := by
  have eq : (a:ℝ)*(h*R)-(b:ℝ)*(m*R) = ((a*h-b*m:ℤ):ℝ)*R := by push_cast; ring
  rw [eq, abs_mul,abs_of_pos hR] at tight
  have small : |((a*h-b*m:ℤ):ℝ)|<1 :=
    (mul_lt_mul_iff_left₀ hR).mp (by simpa using tight)
  rw [abs_lt] at small
  have il : (-1:ℤ)<a*h-b*m := by exact_mod_cast small.1
  have ih : a*h-b*m<(1:ℤ) := by exact_mod_cast small.2
  have zero : a*h-b*m=0 := by omega
  exact ⟨by omega, sub_eq_zero.mp (by rw [eq,zero]; simp)⟩

theorem interval_gap {T U R L A B C D : ℝ} (a b : ℕ)
    (lo : A≤T) (hi : T≤B) (lu : C≤U) (hu : U≤D)
    (one : -L < a*A-b*D) (two : a*B-b*C<L) (bound : L≤R) :
    |a*T-b*U|<R := by
  have a₀ : (0:ℝ)≤a := by positivity
  have b₀ : (0:ℝ)≤b := by positivity
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo a₀, mul_le_mul_of_nonneg_left hi a₀,
    mul_le_mul_of_nonneg_left lu b₀,mul_le_mul_of_nonneg_left hu b₀]

theorem class_interval (h : ℕ) {A B R l u : ℝ} (hl : 0<l) (hlR : l≤R) (hRu : R≤u)
    (lower : A≤h*R) (upper : h*R≤B) : A/u≤h ∧ (h:ℝ)≤B/l := by
  have hu : 0<u := by linarith
  exact ⟨(div_le_iff₀ hu).2 (lower.trans (mul_le_mul_of_nonneg_left hRu (by positivity))),
    (le_div_iff₀ hl).2 ((mul_le_mul_of_nonneg_left hlR (by positivity)).trans upper)⟩

theorem unique_class (h g : ℕ) {A B : ℝ} (lower : A≤h) (upper : (h:ℝ)≤B)
    (single : ∀ k : ℕ, A≤k → (k:ℝ)≤B → k=g) : h=g := single h lower upper

theorem precision_scale {d L U : ℝ} (hd : 0<d) :
    Real.sqrt d*U-Real.sqrt d*L<1 ↔ U-L<1/Real.sqrt d := by
  rw [lt_div_iff₀ (Real.sqrt_pos.2 hd)]
  constructor <;> intro h <;> linarith

theorem unit_index (m : ℕ) (R b : ℝ) (hm : 0<m) (hb : b<R) (pos : 0<b)
    (U : (m:ℝ)*R<2*b) : m=1 := by
  by_contra hn
  have hk : 2≤m := by omega
  have hk' : (2:ℝ)≤m := by exact_mod_cast hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0≤R by linarith)]

theorem prime_saturation {k bound : ℕ} (hk : k≠0) (hb : k≤bound)
    (tested : ∀ l : ℕ, l.Prime → l≤bound → ¬l∣k) : k=1 := by
  by_contra h
  exact tested k.minFac (Nat.minFac_prime h) ((Nat.minFac_le (by omega)).trans hb) (Nat.minFac_dvd k)

theorem eliminate_classes (h d E : ℕ) (nonprincipal : ¬h∣E)
    (covered : ∀ k, k=h → ¬d∣k → k∣E) : d∣h := by
  by_contra bad
  exact nonprincipal (covered h rfl bad)

theorem collision_window {R L previous next : ℝ}
    (before : previous<R) (crossing : R≤next) (step : next-previous<L) :
    0≤next-R ∧ next-R<L := by constructor <;> linarith

theorem stride_progress {s l c δ : ℝ} (pos : 0<s-c) (cap : s+c<l)
    (hlo : s-c≤δ) (hhi : δ≤s+c) : 0<δ ∧ δ<l := by constructor <;> linarith

theorem half_period (k : ℕ) (R : ℝ) :
    ((2*k+1:ℕ):ℝ)*R/2=(k:ℝ)*R+R/2 := by push_cast; ring

theorem no_negative_norm (x y d : ℤ) (hd : d%4=3) : x^2-d*y^2 ≠ -1 := by
  intro eq
  have h : (x^2-d*y^2)%4=3 := by rw [eq]; decide
  rw [Int.sub_emod, Int.mul_emod, hd, Int.sq_emod_four, Int.sq_emod_four] at h
  rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;>
    rcases (show y%2=0 ∨ y%2=1 by omega) with hy|hy <;> rw [hx,hy] at h <;> norm_num at h

end SawtoothRegulator
