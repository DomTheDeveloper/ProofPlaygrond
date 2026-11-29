import FactorError.Grid
import FactorError.Profiles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace FactorError
open Real Finset

theorem harmonic_from_product {B N : ℝ} (hb : 0<B) (hn : 0<N) :
    harmonic (N/B) (sqrt N) = 2*N/(B+sqrt N) := by
  unfold harmonic
  have e := sq_sqrt hn.le
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*N) e]

theorem anchor_transfer {c c₀ p₀ : ℝ} (hc : c₀≠0) (hp : p₀≠0) :
    c/(1+(c₀/p₀-1))=c*p₀/c₀ := by
  rw [show 1+(c₀/p₀-1)=c₀/p₀ by ring]
  field_simp

theorem midpoint_fourth {B N : ℝ} (hb : 0<B) (hn : 0<N) :
    (sqrt ((N/B)*sqrt N))^4*B^2 = N^3 := by
  have s := sq_sqrt (show 0≤N/B*sqrt N by positivity)
  calc
    _ = ((sqrt (N/B*sqrt N))^2)^2*B^2 := by ring
    _ = (N/B)^2*(sqrt N)^2*B^2 := by rw [s,mul_pow]
    _ = N^3 := by rw [sq_sqrt hn.le]; field_simp

theorem rounding_budget {p U d c : ℝ} (hp : 0<p) (hu : p≤U)
    (err : relative c p≤d) (budget : d*U < 1/2) : |c-p| < 1/2 := by
  have hd : 0≤d := (abs_nonneg _).trans err
  rw [absolute_error hp]
  exact ((mul_le_mul_of_nonneg_right err hp.le).trans (mul_le_mul_of_nonneg_left hu hd)).trans_lt budget

theorem rounding_threshold {L U : ℝ} {M : ℕ} (hm : 0<M) (hu : 1/2<U) :
    radius 1 (stepRatio L U M)*U < 1/2 ↔
    log (U/L)/log ((1+1/(2*U))/(1-1/(2*U))) < (M:ℝ) := by
  let a : ℝ := 1/(2*U)
  have u : 0<U := by linarith
  have a₀ : 0<a := by dsimp [a]; positivity
  have a₁ : a<1 := (div_lt_one (by positivity : 0<2*U)).mpr (by linarith)
  have k : 1<(1+a)/(1-a) := (one_lt_div (by linarith)).mpr (by linarith)
  have ma : 0<(M:ℝ) := by exact_mod_cast hm
  let t := log (U/L)/(M:ℝ)
  have et := exp_pos t
  have ae : a*U=1/2 := by dsimp [a]; field_simp
  change (exp t-1)/(exp t+1)*U < 1/2 ↔ log (U/L)/log ((1+a)/(1-a)) < (M:ℝ)
  conv_lhs => rw [←ae,mul_lt_mul_iff_left₀ u]
  have eq : (exp t-1)/(exp t+1)<a ↔ exp t<(1+a)/(1-a) := by
    rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  rw [eq,←exp_log (show 0<(1+a)/(1-a) by linarith) ,exp_lt_exp,log_exp,div_lt_iff₀ (log_pos k)]
  dsimp [t]; rw [div_lt_iff₀ ma]; constructor <;> intro h <;> linarith

theorem jacobian_weight (p N : ℝ) :
    HasDerivAt (fun n : ℝ => n/p) (1/p) N := (hasDerivAt_id N).div_const p

theorem log_uniform_error_event {c p e : ℝ} (hp : 0<p) (he : 0<1+e) :
    c/p-1≤e ↔ c/(1+e)≤p := by
  rw [div_le_iff₀ he,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- The arithmetic part of the two-list cover once the CRT representative
is y, with 0 ≤ y < 2M. The correction can start at −1. -/
theorem two_list_copies {K L M y z t : ℤ} (hk : 0<K) (hm : 0<M)
    (hy : 0≤y) (hy' : y<2*M) (hz : 0≤z) (hw : z<(K*L-1)*M) (rep : z=y+t*M) :
    ∃ k l : ℤ, 0≤k ∧ k<K ∧ 0≤l ∧ l<L ∧ z=y+(k+(l*K-1))*M := by
  have tlo : -1 ≤ t := by
    by_contra! h; have ht : t≤ -2 := by omega
    have := mul_le_mul_of_nonneg_right ht hm.le; linarith
  have thi : t < K*L-1 := by
    by_contra! h; have := mul_le_mul_of_nonneg_right h hm.le; linarith
  refine ⟨(t+1)%K,(t+1)/K,Int.emod_nonneg _ hk.ne',Int.emod_lt_of_pos _ hk,
    Int.ediv_nonneg (by omega) hk.le,(Int.ediv_lt_iff_lt_mul hk).mpr (by nlinarith),?_⟩
  have decomp := Int.emod_add_mul_ediv (t+1) K
  have eq : (t+1)%K + ((t+1)/K*K-1) = t := by rw [mul_comm ((t+1)/K)]; omega
  rw [eq,rep]

theorem table_cost_amgm (K L a b : ℝ) :
    4*(K*L)*(a*b) ≤ (K*a+L*b)^2 := by nlinarith [sq_nonneg (K*a-L*b)]

theorem gap_from_excluded_heights {r H d start count : ℕ} (lo : start≤H)
    (hit : H^2=r+d^2) (miss : ∀ h, start≤h → h<start+count → ∀ e : ℕ, h^2≠r+e^2) :
    (start+count)^2≤r+d^2 := by
  have bound : start+count≤H := by by_contra! h; exact miss _ lo h _ hit
  rw [← hit]; exact Nat.pow_le_pow_left bound _

/-- Lower bound on the gap at a polynomial exclusion, given a relative distance z. -/
theorem error_clearance {v z : ℝ} (hz : 0≤z) (hz₁ : z≤1) (hv : 0≤v)
    (gap : v≤1-z ∨ 1+z≤v) : 2*z-z^2 ≤ |v^2-1| := by
  rcases gap with h|h
  · have hsq := pow_le_pow_left₀ hv h 2
    exact le_trans (by nlinarith : 2*z-z^2 ≤ -(v^2-1)) (neg_le_abs _)
  · have hsq := pow_le_pow_left₀ (by linarith : 0≤1+z) h 2
    exact le_trans (by nlinarith [sq_nonneg z] : 2*z-z^2 ≤ v^2-1) (le_abs_self _)

/-- Fourier transform convention used in the archived local count. -/
def localFourier (m k : ℕ) (S : Finset ℕ) : ℂ :=
  ∑ t ∈ S, Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) * (t:ℂ)/(m:ℂ))

def periodicMean (L R M : ℕ) : ℝ := (L:ℝ)*R/M
def discrepancyBound (M : ℕ) (primes : Finset ℕ) (c B : ℕ → ℝ) : ℝ :=
  ((1+log M)/M)*∏ s ∈ primes, (c s+s*B s)
def momentLimit (s c : ℕ) (w : ℕ → ℕ) : ℤ :=
  s*(∑ t ∈ Finset.range s, (w t:ℤ)^2)-(c:ℤ)^16

theorem survivor_lower {count mean error : ℝ} (h : |count-mean|≤error) :
    mean-error≤count := by have := (abs_le.mp h).1; linarith

/-- Arithmetic consequences when conjugate frequencies each attain the same
sixteenth moment and Parseval supplies the total. -/
theorem paired_moment {total dc peak rest : ℝ} (nonneg : 0≤rest)
    (parseval : total=dc+peak^16+peak^16+rest) : 2*peak^16≤total-dc := by linarith

def orderExponent (bits cutoff : ℕ) :=
  ∏ l ∈ (Finset.range (cutoff+1)).filter Nat.Prime, l^(Nat.log l (2^bits))

theorem order_multiple {G : Type*} [Monoid G] {a : G} {d k : ℕ}
    (order : a^d=1) (h : d ∣ k) : a^k=1 := by
  obtain ⟨v,rfl⟩ := h; rw [pow_mul,order,one_pow]

def sparseObstruction (n low high : ℕ) : Prop :=
  (∃ l, Nat.Prime l ∧ high<l ∧ l∣n) ∨
  (∃ l k, Nat.Prime l ∧ Nat.Prime k ∧ low<l ∧ low<k ∧ l*k∣n)

/-- External analytic inputs of the extended survivor calculation. Statements
are recorded explicitly, independently of the finite certificate theorems. -/
def LocalDiscrepancyClaim (L R M : ℕ) (primes : Finset ℕ) (c B : ℕ → ℝ) (count : ℕ) : Prop :=
  |(count:ℝ)-periodicMean L R M| ≤ discrepancyBound M primes c B

def KloostermanBound (p a b : ℕ) : Prop :=
  ‖∑ u ∈ Finset.Ico 1 p, Complex.exp (2*(Real.pi:ℂ)*Complex.I*
    ((a*u+b*(Nat.powMod u (p-2) p):ℕ):ℂ)/(p:ℂ))‖ ≤ 2*sqrt p

end FactorError
