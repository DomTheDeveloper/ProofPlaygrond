module

public import SawtoothRegulator.Moments
public import SawtoothRegulator.Weights
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace SawtoothRegulator.Search

def locate (bit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, L, _ => L
  | k+1, L, U =>
    let M := (L+U)/2
    if bit L M then locate bit k L M else locate bit k (M+1) U

theorem locate_correct (bit : ℕ → ℕ → Bool) (p : ℕ)
    (reliable : ∀ l m, bit l m=true ↔ l≤p ∧ p≤m) (k L U : ℕ)
    (lo : L≤p) (hi : p≤U) (size : U-L<2^k) : locate bit k L U=p := by
  induction k generalizing L U with
  | zero => simp only [locate,pow_zero] at *; omega
  | succ k ih =>
    rw [pow_succ] at size
    simp only [locate]
    split
    next h =>
      have m := (reliable _ _).mp h
      exact ih _ _ lo m.2 (by omega)
    next h =>
      have right : (L+U)/2<p := by
        by_contra! b
        exact h ((reliable _ _).mpr ⟨lo,b⟩)
      exact ih _ _ (by omega) hi (by omega)

def oddBlock (L U : ℕ) := (Finset.Icc L U).filter (fun n => n%2=1)
def parityBit (N L U : ℕ) : Bool := let s := oddBlock L U
  decide (((s.card:ℤ)-(∑ n∈s, chi N n))%2=1)

theorem parity_bit_correct {p q L U : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : q<p) (low : q<L) (high : U<2*q) (odd : p%2=1) :
    parityBit (p*q) L U=true ↔ L≤p ∧ p≤U := by
  let s := oddBlock L U
  have rng : ∀ n∈s, q<n ∧ n<2*q ∧ n%2=1 := by
    intro n hn
    obtain ⟨⟨hl,hu⟩,ho⟩ : (L≤n ∧ n≤U) ∧ n%2=1 := by simpa [s,oddBlock] using hn
    exact ⟨low.trans_le hl,hu.trans_lt high,ho⟩
  have h := constant_moment_branch hp hq pq s rng
  have setmem : p∈s ↔ L≤p ∧ p≤U := by simp [s,oddBlock,odd]
  change decide (((s.card:ℤ)-(∑ n∈s, chi (p*q) n))%2=1)=true ↔ _
  rw [decide_eq_true_eq]
  change _ % 2 = (if p∈s then (1:ℤ) else 0)%2 at h
  by_cases hp' : p∈s
  · simpa [hp', setmem.mp hp'] using (show ((_ : ℤ)%2=1) ↔ True from iff_true_intro (by simpa [hp'] using h))
  · have h0 : ((s.card:ℤ)-∑ n∈s, chi (p*q) n)%2=0 := by simpa [hp'] using h
    rw [h0,← setmem]; simp [hp']

theorem tangent_remainder {M p N u v : ℝ} (hm : M≠0) (hp : p≠0) :
    (u*p+v*N/p)-(u*M+v*N/M) =
    (p-M)*(u-v*N/M^2)+(v*N/(p*M^2))*(p-M)^2 := by field_simp; ring

theorem two_level_error {a b t V : ℝ} (hv : 0<V) (ha : |a|≤1/V)
    (hb : |b|≤1/V^2) (ht : |t|≤V/2) :
    |t*a+b*t^2| ≤ 3/4 := by
  have h₁ := mul_le_mul ht ha (abs_nonneg a) (by positivity : 0≤V/2)
  have sq : |t|^2≤(V/2)^2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₂ := mul_le_mul hb sq (sq_nonneg _) (by positivity : 0≤1/V^2)
  have eq₁ : V/2*(1/V)=1/2 := by field_simp
  have eq₂ : 1/V^2*(V/2)^2=1/4 := by field_simp; ring
  have bound := abs_add_le (t*a) (b*t^2)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)] at bound
  rw [sq_abs] at h₂
  rw [eq₁] at h₁; rw [eq₂] at h₂
  linarith

theorem at_most_two_levels {x : ℝ} {a b : ℤ}
    (ha : |(a:ℝ)-x| ≤ 3/4) (hb : |(b:ℝ)-x| ≤ 3/4) : |a-b|≤1 := by
  rw [abs_le] at ha hb ⊢
  have upper : (a:ℝ)-b<2 := by linarith
  have lower : -(2:ℝ)<a-b := by linarith
  have u : a-b<2 := by exact_mod_cast upper
  have l : -2<a-b := by exact_mod_cast lower
  omega

theorem supported_count_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i∈s, (1+f i) = ∑ t∈s.powerset, ∏ i∈t, f i := Finset.prod_one_add s

/-- A fixed execution semantics determines both the result and the charged work.
Supplying an arbitrary cost after an answer is known does not instantiate this interface. -/
structure Model (ι ο : Type) where
  Program : Type
  run : Program → ι → ℕ → Option ο

def PolyTime {ι ο : Type} (M : Model ι ο) (bits : ι → ℕ) (target : ι → ο → Prop) : Prop :=
  ∃ P : M.Program, ∃ C k : ℕ, ∀ i, ∃ y, M.run P i (C*(1+bits i)^k)=some y ∧ target i y

structure Query where
  N : ℕ
  L : ℕ
  U : ℕ

def Balanced (n p q : ℕ) : Prop := n=p*q ∧ q<p ∧ q.Prime ∧ p.Prime ∧ q.log2=p.log2

def UniformMidpoint (M : Model Query Bool) : Prop :=
  PolyTime M (fun t => t.N.log2+t.L.log2+t.U.log2+3) fun t out =>
    ∀ p q, Balanced t.N p q → (out=true ↔ t.L≤p ∧ p≤t.U)

structure MomentQuery where
  N : ℕ
  a : ℕ
  H : ℕ
  j : ℕ

def ScheduledMoments (M : Model MomentQuery ℤ) (scheduled : MomentQuery → Prop) : Prop :=
  PolyTime M (fun t => t.N.log2+t.a.log2+t.H.log2+t.j+3) fun t out =>
    scheduled t → out=moment t.N t.a t.H t.j

def UniformFactoring (M : Model ℕ ℕ) : Prop :=
  PolyTime M (fun N => N.log2+1) fun N answer =>
    ∀ p q, Balanced N p q → properFactor N answer

structure TwistedInput where
  N : ℕ
  multiplier : ℕ
  precision : ℕ

def UniformLEnclosure (M : Model TwistedInput (ℚ × ℚ))
    (admissible : TwistedInput → Prop) (value : TwistedInput → ℝ) : Prop :=
  PolyTime M (fun x => x.N.log2+x.multiplier.log2+x.precision+2) fun x bounds =>
    admissible x → (bounds.1:ℝ)≤value x ∧ value x≤(bounds.2:ℝ) ∧
      (bounds.2-bounds.1:ℚ)≤1/(2:ℚ)^x.precision

/-- A precise fixed-input incidence requirement for a supplied family of finite descent searches.
The input field and the entire reachable parent history stay fixed under the count. -/
def PrescribedFieldIncidence {History Trial : Type} (reachable : ℕ → History → Prop)
    (box : ℕ → History → Finset Trial) (useful : ℕ → History → Trial → Bool)
    (denom : ℕ → History → ℕ) : Prop :=
  ∀ D h, reachable D h → (box D h).Nonempty ∧
    (box D h).card ≤ denom D h * ((box D h).filter (fun t => useful D h t=true)).card

/-- Composition of a scheduled finite sum and a uniform per-call cost. The overhead and
the moment evaluator must be costed in the same concrete machine model. -/
theorem scheduled_cost {ι : Type*} (s : Finset ι) (cost : ι → ℕ)
    (overhead B C b k l : ℕ) (calls : s.card≤B*(1+b)^k)
    (budget : ∀ i∈s, cost i≤C*(1+b)^l) :
    overhead+(∑ i∈s, cost i)≤overhead+B*C*(1+b)^(k+l) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i∈s, C*(1+b)^l := Finset.sum_le_sum budget
    _ = s.card*(C*(1+b)^l) := by simp
    _ ≤ (B*(1+b)^k)*(C*(1+b)^l) := Nat.mul_le_mul_right _ calls
    _ = _ := by rw [pow_add]; ring

/-- Summing error budgets along a reached path does not assume independence. -/
theorem path_error_telescope (P ε : ℕ → ℝ) (k : ℕ)
    (start : P 0=0) (step : ∀ i<k, P (i+1)≤P i+ε i) :
    P k≤∑ i∈Finset.range k, ε i := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (step k (by omega)).trans (add_le_add (ih fun i h => step i (by omega)) (le_refl (ε k)))

/-- A polynomially bounded public twist list and complete scalar navigation yield
a genuine divisor when the algebraic coverage hypotheses are supplied. -/
theorem twist_list_reduction (N : ℕ) (twists : List ℕ) (center : ℕ → ℕ)
    (coverage : ∃ m∈twists, properFactor N (Nat.gcd (center m) N)) :
    ∃ d∈twists.map (fun m => Nat.gcd (center m) N), properFactor N d := by
  obtain ⟨m,hm,certificate⟩ := coverage
  exact ⟨_,List.mem_map.mpr ⟨m,hm,rfl⟩,certificate⟩


end SawtoothRegulator.Search
