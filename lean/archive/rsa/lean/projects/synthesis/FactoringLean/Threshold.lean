import FactoringLean.Plateau
import FactoringLean.Combined
import FactoringLean.ImportedDirections
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace FactoringLean.Bridge
open Finset

def sigma (N : ℕ) : ℕ := ∑ d ∈ N.divisors, d

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p+1 := by
  simp [sigma,hp.divisors,ne_of_lt hp.one_lt,Nat.add_comm]

theorem sigma_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) :
    sigma (p*q)=p*q+1+(p+q) := by
  have hc := (Nat.coprime_primes hp hq).2 hqp.ne.symm
  change (∑ d ∈ (p*q).divisors, d) = _
  rw [hc.sum_divisors_mul]
  change sigma p*sigma q=_
  rw [sigma_prime hp,sigma_prime hq]
  ring

theorem sigma_from_pascal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hqp : q<p) (hb : p<2*q) :
    sigma (p*q)=p*q+1+readFactor (p*q) (2*(p*q)).sqrt := by
  rw [sigma_pq hp hq hqp,public_sum hp hq hq2 hqp hb]

/-- A single public threshold for any rational direction with a ≥ b > 0. -/
def ratioThreshold (N a b : ℕ) : ℕ :=
  N+1+((((a+b)^2*N-1)/(a*b)).sqrt+1)

theorem ratio_threshold {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (hb : 0<b) (hab : b≤a) :
    ratioThreshold (p*q) a b ≤ sigma (p*q) ↔ a*q≤b*p := by
  have ha : 0<a := by omega
  have hden : 0<a*b := by positivity
  have hn : 0<(a+b)^2*(p*q) := by have := hp.pos; have := hq.pos; positivity
  have hd : (a+b)^2*(p*q) ≤ a*b*(p+q)^2 ↔ a*q ≤ b*p := by
    exact_mod_cast SemiprimeDirections.ratio_cut (p:=(p:ℤ)) (q:=(q:ℤ)) (a:=(a:ℤ))
      (d:=(b:ℤ)) (by exact_mod_cast hq.pos) (by exact_mod_cast hqp)
      (by exact_mod_cast hb) (by exact_mod_cast hab)
  unfold ratioThreshold
  rw [sigma_pq hp hq hqp,Nat.add_le_add_iff_left]
  change (((a+b)^2*(p*q)-1)/(a*b)).sqrt < p+q ↔ _
  rw [Nat.sqrt_lt,Nat.div_lt_iff_lt_mul hden,←hd]
  rw [pow_two (p+q),Nat.mul_comm (a*b)]
  omega

/-- Multiply by a known coprime m to make an abundance query. Every such test is
a comparison of the same unknown p+q. -/
theorem multiplier_threshold {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (hcop : m.Coprime (p*q)) :
    2*(m*(p*q)) < sigma (m*(p*q)) ↔ 2*(m*(p*q)) < sigma m*(p*q+1+(p+q)) := by
  have h : sigma (m*(p*q))=sigma m*sigma (p*q) := hcop.sum_divisors_mul
  rw [h,sigma_pq hp hq hqp]

/-- Smaller-factor threshold for integer bisection. Clamping makes the oracle exact
on every nonnegative t, including the unused tail of the last dyadic block. -/
def branch (compareSigma : ℕ → ℕ → Bool) (N t : ℕ) : Bool :=
  if N.sqrt≤t then true else if t=0 then false else compareSigma N (N+1+t+((N-1)/t+1))

theorem branch_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (cmp : ℕ → ℕ → Bool) (hc : ∀ h, cmp (p*q) h = true ↔ h ≤ sigma (p*q)) (t : ℕ) :
    branch cmp (p*q) t = true ↔ q ≤ t := by
  have hs := factor_sqrt_bounds hq.pos hqp
  by_cases ht : (p*q).sqrt≤t
  · simp [branch,ht,le_trans hs.1 ht]
  by_cases hz : t=0
  · subst t; simp [branch,ht,Nat.ne_of_gt hq.pos]
  have htp : t<p := by omega
  have hprod : 0<p*q := Nat.mul_pos hp.pos hq.pos
  have ht' : 0<t := by omega
  simp only [branch,ite_eq_right ht,ite_eq_right hz,hc,sigma_pq hp hq hqp]
  have hlin : (p*q-1)/t < p+q-t ↔ p*q ≤ (p+q-t)*t := by
    rw [Nat.div_lt_iff_lt_mul ht']; omega
  have hmain : p*q ≤ (p+q-t)*t ↔ q≤t := by
    have hle : t≤p+q := by omega
    have he : (p:ℤ)*q ≤ ((p+q:ℤ)-t)*t ↔ (q:ℤ)≤t := by
      have hpos : 0<(p:ℤ)-t := by exact_mod_cast (show (t:ℤ)<p by exact_mod_cast htp) |> fun h => sub_pos.mpr h
      have id : ((p+q:ℤ)-t)*t-p*q=(p-t)*(t-q) := by ring
      constructor
      · intro h
        by_contra! hn
        nlinarith only [id,h,mul_neg_of_pos_of_neg hpos (sub_neg.mpr hn)]
      · intro h
        nlinarith only [id,mul_nonneg hpos.le (sub_nonneg.mpr h)]
    zify [hle]
    exact he
  omega

def factorWith (cmp : ℕ → ℕ → Bool) (N : ℕ) : ℕ×ℕ :=
  let q := (Search.bisect (branch cmp N) 0 (Search.depth N)).point
  (N/q,q)

theorem factorWith_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (cmp : ℕ → ℕ → Bool) (hc : ∀ h, cmp (p*q) h = true ↔ h ≤ sigma (p*q)) :
    factorWith cmp (p*q)=(p,q) ∧
    (Search.bisect (branch cmp (p*q)) 0 (Search.depth (p*q))).probes.length=Search.depth (p*q) := by
  have hqK := (factor_sqrt_bounds hq.pos hqp).1
  have hk : (p*q).sqrt+1≤2^(Search.depth (p*q)) := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hband : Search.WithinBand (branch cmp (p*q)) q 0 := by
    intro t
    have hh := branch_iff hp hq hqp cmp hc t
    cases h : branch cmp (p*q) t <;> simp [h] at hh ⊢ <;> omega
  have h := Search.bisect_error hband 0 (Search.depth (p*q)) (by omega) (by omega)
  have he : (Search.bisect (branch cmp (p*q)) 0 (Search.depth (p*q))).point=q := by omega
  exact ⟨by simp [factorWith,he,Nat.mul_div_cancel _ hq.pos],Search.query_count ..⟩

theorem three_cuts {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hqp : q<p) (hbal : p<2*q) (hb : 0<b) (ha : b≤a) :
    direction (p*q) (Nat.sqrt (p*q*b/a)) = true ↔
      ratioThreshold (p*q) a b ≤ p*q+1+readFactor (p*q) (2*(p*q)).sqrt := by
  rw [←sigma_from_pascal hp hq hq2 hqp hbal,ratio_threshold hp hq hqp hb ha,
    ratio_branch hp hq hq2 hqp hbal hb ha]

end FactoringLean.Bridge
