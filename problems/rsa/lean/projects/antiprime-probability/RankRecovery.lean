import RankCover
import RectangleSieve

/-! A product-only dyadic search over ranked public intervals. -/
namespace Antiprime.RankRecovery

open RankCover
open RectangleSieve (columnResidue findWith)

abbrev Predictor := ℕ → ℕ → ℕ

/-- Rank one guarantees eventual coverage independently of all predictions. -/
def center (predict : Predictor) (N i : ℕ) : ℕ :=
  if i = 1 then 1 else predict N i

/-- A stage of budget B and row width W, evaluated by modular column products. -/
def stageWith (N B W : ℕ) (c : ℕ → ℕ) : Option ℕ :=
  let A := rows W N.sqrt
  let C := columnsWith B W N.sqrt c
  findWith N A C (columnResidue N A)

theorem stageWith_sound {N B W g : ℕ} {c : ℕ → ℕ}
    (hit : stageWith N B W c = some g) : g ∣ N ∧ 1 < g ∧ g < N :=
  RectangleSieve.findWith_sound hit

/-- A single rank certificate forces recovery. Its divisor need not be prime. -/
theorem stageWith_complete {N B W i q : ℕ} (c : ℕ → ℕ)
    (hN : 1 < N) (hq : 1 < q) (hd : q ∣ N) (hU : q ≤ N.sqrt)
    (hW : 0 < W) (hi : 0 < i) (hir : i ≤ B)
    (budget : i * dist (c i) q ≤ B^2) :
    ∃ g, stageWith N B W c = some g ∧ g ∣ N ∧ 1 < g ∧ g < N := by
  obtain ⟨a,ha,b,hb,s⟩ := coverWith c hW (by omega : 0 < q) hU hi hir budget
  apply RectangleSieve.findWith_complete hN _ _ _
  · exact fun b _ => RectangleSieve.columnResidue_spec N _ b
  · intro a ha b hb
    obtain ⟨hl,hu⟩ := sum_boundsWith ha hb
    exact ⟨hl,hu.trans_lt (Nat.sqrt_lt_self hN)⟩
  · refine ⟨a,ha,b,hb,?_⟩
    simpa [s,Nat.gcd_eq_right hd] using hq

/-- Exact success, including hits from unpredicted multiples and full-gcd collisions. -/
theorem stageWith_iff {N B W : ℕ} (hN : 1 < N) (c : ℕ → ℕ) :
    (∃ g, stageWith N B W c = some g) ↔
    ∃ a ∈ rows W N.sqrt, ∃ b ∈ columnsWith B W N.sqrt c, 1 < N.gcd (a+b) := by
  apply RectangleSieve.succeeds_iff hN _ _ _
  · exact fun b _ => RectangleSieve.columnResidue_spec N _ b
  · intro a ha b hb
    obtain ⟨hl,hu⟩ := sum_boundsWith ha hb
    exact ⟨hl,hu.trans_lt (Nat.sqrt_lt_self hN)⟩

private theorem semiprime_proper {p q g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : g ∣ p*q) (hg : 1<g) (hn : g<p*q) : g=p ∨ g=q := by
  by_cases hpg : p ∣ g
  · obtain ⟨v,rfl⟩ := hpg
    have hv : v ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases (Nat.dvd_prime hq).mp hv with rfl | rfl
    · simp
    · omega
  · have hcop := (hp.coprime_iff_not_dvd.mpr hpg).symm
    exact Or.inr (((Nat.dvd_prime hq).mp (hcop.dvd_of_dvd_mul_left hd)).resolve_left (by omega))

/-- On a sorted semiprime, a stage succeeds exactly when a tested sum is a
multiple of the smaller prime. Padding and multiples may produce earlier hits. -/
theorem stageWith_iff_small_dvd {p q B W : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ord : q ≤ p) (c : ℕ → ℕ) :
    (∃ g, stageWith (p*q) B W c = some g) ↔
    ∃ a ∈ rows W (p*q).sqrt, ∃ b ∈ columnsWith B W (p*q).sqrt c, q ∣ a+b := by
  have hN : 1 < p*q := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hp.two_le hq.two_le)
  rw [stageWith_iff hN]
  constructor
  · rintro ⟨a,ha,b,hb,hg⟩
    obtain ⟨hl,hu⟩ := sum_boundsWith ha hb
    have hle := Nat.gcd_le_right (p*q) hl
    have gd := Nat.gcd_dvd_right (p*q) (a+b)
    rcases semiprime_proper hp hq (Nat.gcd_dvd_left _ _) hg
        (hle.trans_lt (hu.trans_lt (Nat.sqrt_lt_self hN))) with eq | eq
    · have hqp : q = p := by
        by_contra h
        have hlt : (p*q).sqrt < p := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
        omega
      have e : (p*q).gcd (a+b) = q := eq.trans hqp.symm
      exact ⟨a,ha,b,hb,e ▸ gd⟩
    · exact ⟨a,ha,b,hb,eq ▸ gd⟩
  · rintro ⟨a,ha,b,hb,d⟩
    have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a+b) (by omega : 0<p*q))
      (Nat.dvd_gcd (dvd_mul_left q p) d)
    exact ⟨a,ha,b,hb,hq.one_lt.trans_le le⟩

def stage (predict : Predictor) (N j : ℕ) : Option ℕ :=
  stageWith N (2^j) (2^j) (center predict N)

/-- Examine exponents in increasing order, stopping at the first proper divisor. -/
def solveUpTo (predict : Predictor) (N j : ℕ) : Option ℕ :=
  (List.range (j+1)).findSome? (stage predict N)

theorem solveUpTo_sound {predict : Predictor} {N j g : ℕ}
    (hit : solveUpTo predict N j = some g) : g ∣ N ∧ 1 < g ∧ g < N := by
  obtain ⟨_,_,hs⟩ := List.exists_of_findSome?_eq_some hit
  exact stageWith_sound hs

/-- A predicted multiple in the square-root range yields the same early-stop
guarantee. This includes multiples which are not divisors of the input. -/
theorem solveUpTo_of_multiple_certificate {N j t i q x : ℕ} (predict : Predictor)
    (hN : 1 < N) (hq : 1 < q) (hd : q ∣ N) (hx : 0 < x) (hxq : q ∣ x) (hU : x ≤ N.sqrt)
    (ht : t ≤ j) (hi : 0 < i) (hir : i ≤ 2^t)
    (budget : i * dist (center predict N i) x ≤ (2^t)^2) :
    ∃ g, solveUpTo predict N j = some g ∧ g ∣ N ∧ 1 < g ∧ g < N := by
  obtain ⟨a,ha,b,hb,s⟩ := coverWith (center predict N) (Nat.two_pow_pos t)
    hx hU hi hir budget
  have hge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega : 0<N)) (Nat.dvd_gcd hd hxq)
  obtain ⟨d,hs⟩ := (stageWith_iff (B := 2^t) (W := 2^t) hN (center predict N)).mpr
    ⟨a,ha,b,hb,by rw [s]; exact hq.trans_le hge⟩
  have success : (solveUpTo predict N j).isSome := List.findSome?_isSome_iff.mpr
    ⟨t,List.mem_range.mpr (by omega), by change (stageWith N (2^t) (2^t) _).isSome; simp [hs]⟩
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp success
  exact ⟨g,hg,solveUpTo_sound hg⟩

theorem solveUpTo_of_certificate {N j t i q : ℕ} (predict : Predictor)
    (hN : 1 < N) (hq : 1 < q) (hd : q ∣ N) (hU : q ≤ N.sqrt)
    (ht : t ≤ j) (hi : 0 < i) (hir : i ≤ 2^t)
    (budget : i * dist (center predict N i) q ≤ (2^t)^2) :
    ∃ g, solveUpTo predict N j = some g ∧ g ∣ N ∧ 1 < g ∧ g < N :=
  solveUpTo_of_multiple_certificate predict hN hq hd (by omega) (dvd_refl q) hU ht hi hir budget

/-- Round a positive integer score up to a power of two. -/
def ceilExponent (T : ℕ) : ℕ :=
  if T ≤ 1 then 0 else (T-1).log2+1

theorem ceilExponent_bounds {T : ℕ} (ht : 0<T) :
    T ≤ 2^(ceilExponent T) ∧ 2^(ceilExponent T) < 2*T := by
  by_cases small : T ≤ 1
  · simp only [ceilExponent,ite_eq_left small,pow_zero]
    omega
  · have upper : T-1 < 2^((T-1).log2+1) := Nat.lt_log2_self
    have lower := Nat.log2_self_le (by omega : T-1 ≠ 0)
    simp only [ceilExponent,ite_eq_right small,pow_succ] at upper ⊢
    omega

/-- A positive score T satisfying the two rank inequalities yields a successful
dyadic search whose last permitted budget is strictly below 2T. -/
theorem solveUpTo_of_score {N T i q x : ℕ} (predict : Predictor)
    (hN : 1 < N) (hq : 1 < q) (hd : q ∣ N) (hx : 0 < x) (hxq : q ∣ x) (hU : x ≤ N.sqrt)
    (hi : 0 < i) (hir : i ≤ T) (budget : i * dist (center predict N i) x ≤ T^2) :
    2^(ceilExponent T) < 2*T ∧
    ∃ g, solveUpTo predict N (ceilExponent T) = some g ∧ g ∣ N ∧ 1 < g ∧ g < N := by
  obtain ⟨ht,hu⟩ := ceilExponent_bounds (hi.trans_le hir)
  refine ⟨hu,solveUpTo_of_multiple_certificate predict hN hq hd hx hxq hU
    (le_refl _) hi (hir.trans ht) (budget.trans ?_)⟩
  simpa only [pow_two] using Nat.mul_le_mul ht ht

/-- The least j with (2^j)^2 ≥ floor(sqrt N)−1, computed using integer square roots. -/
def lastExponent (N : ℕ) : ℕ :=
  if N.sqrt ≤ 2 then 0 else ((N.sqrt-2).sqrt).log2+1

theorem lastExponent_fits (N : ℕ) : N.sqrt-1 ≤ (2^(lastExponent N))^2 := by
  by_cases small : N.sqrt ≤ 2
  · simp only [lastExponent,ite_eq_left small,pow_zero,one_pow]
    omega
  · have bound : (N.sqrt-2).sqrt < 2^((N.sqrt-2).sqrt.log2+1) := Nat.lt_log2_self
    have enough := Nat.sqrt_lt'.mp bound
    simp only [lastExponent,ite_eq_right small]
    omega

theorem lastExponent_le_iff (N j : ℕ) :
    lastExponent N ≤ j ↔ N.sqrt-1 ≤ (2^j)^2 := by
  by_cases small : N.sqrt ≤ 2
  · have h : 1 ≤ (2^j)^2 := Nat.pow_pos (Nat.two_pow_pos _)
    simp only [lastExponent,ite_eq_left small,Nat.zero_le,true_iff]
    omega
  · have hpos : 0 < (N.sqrt-2).sqrt := Nat.le_sqrt.mpr (by omega)
    have he : ((N.sqrt-2).sqrt).log2+1 ≤ j ↔ (N.sqrt-2).sqrt < 2^j :=
      Nat.log2_lt (by omega)
    simp only [lastExponent,ite_eq_right small]
    rw [he,Nat.sqrt_lt']
    omega

def solve (predict : Predictor) (N : ℕ) : Option ℕ := solveUpTo predict N (lastExponent N)

theorem solve_complete {p q : ℕ} (predict : Predictor) (hq : 1 < q) (ord : q ≤ p) :
    ∃ g, solve predict (p*q) = some g ∧ g ∣ p*q ∧ 1 < g ∧ g < p*q := by
  have hU : q ≤ (p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_right q ord)
  have hN : 1 < p*q := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul (by omega) (by omega))
  have hb := lastExponent_fits (p*q)
  apply solveUpTo_of_certificate predict hN hq (dvd_mul_left q p) hU
    (le_refl _) (i := 1) (by decide) (Nat.two_pow_pos _)
  have at_one : center predict (p*q) 1 = 1 := rfl
  rw [at_one,one_mul]
  change (q-1)+(1-q) ≤ (2^(lastExponent (p*q)))^2
  omega

/-- Reconstruct the larger prime first, including the repeated-prime case. -/
def getPairsWith (predict : Predictor) (N : ℕ) : Option (ℕ × ℕ) :=
  (solve predict N).map fun g => (max g (N/g),min g (N/g))

theorem getPairsWith_complete {p q : ℕ} (predict : Predictor)
    (hp : p.Prime) (hq : q.Prime) (ord : q ≤ p) :
    getPairsWith predict (p*q) = some (p,q) := by
  obtain ⟨g,hit,hd,hg,hn⟩ := solve_complete predict hq.one_lt ord
  have alternatives := semiprime_proper hp hq hd hg hn
  rcases alternatives with rfl | rfl
  · simp [getPairsWith,hit,hp.ne_zero,max_eq_left ord,min_eq_right ord]
  · simp [getPairsWith,hit,hq.ne_zero,max_eq_right ord,min_eq_left ord]

/-- Public ratio centers in the reference implementation. The dyadic row indexed by
k ≥ 1 enumerates the odd numerators between 2^t and 2^(t+1), for t = log₂(k)+1. -/
def ratioPredictor (N i : ℕ) : ℕ :=
  if i ≤ 1 then 1 else if i = 2 then N.sqrt else if i = 3 then (N/2).sqrt else
    let k := i-3
    (((2^(k.log2+1))*N)/(2*k+1)).sqrt

def getPairs (N : ℕ) : Option (ℕ × ℕ) := getPairsWith ratioPredictor N

theorem getPairs_complete {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : q ≤ p) :
    getPairs (p*q) = some (p,q) := getPairsWith_complete _ hp hq ord

theorem getPairs_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    getPairs (p*q) = some (max p q, min p q) := by
  rcases le_total q p with h | h
  · simpa only [max_eq_left h,min_eq_right h] using getPairs_complete hp hq h
  · simpa only [Nat.mul_comm q p,max_eq_right h,min_eq_left h] using getPairs_complete hq hp h

-- Executable control: (none, some 7, false, true). The B=2 sieve for
-- 217=31·7 hits 14 although no tested cell equals 7.
#eval
  let c := center ratioPredictor 217
  let cells := (columnsWith 2 2 14 c).flatMap (RectangleSieve.column (rows 2 14))
  (stage ratioPredictor 217 0,stage ratioPredictor 217 1,cells.contains 7,cells.contains 14)

end Antiprime.RankRecovery

#print axioms Antiprime.RankRecovery.getPairs_of_primes
#print axioms Antiprime.RankRecovery.stageWith_iff_small_dvd
#print axioms Antiprime.RankRecovery.solveUpTo_of_score
#print axioms Antiprime.RankRecovery.lastExponent_le_iff
