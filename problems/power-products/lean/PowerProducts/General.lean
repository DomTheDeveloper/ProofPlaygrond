module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The least perfect-power product at a prime exponent (OEIS A343881).
The first two definitions have the same statements as the archived conjecture. -/

@[expose] public section

namespace OeisA343881

def IsCandidate (n k m : ℕ) : Prop :=
  k < m ∧ ∃ c x y : ℕ,
    0 < c ∧ 0 < x ∧ x < n ∧ 0 < y ∧ y < n ∧ k ^ x * m ^ y = c ^ n

def IsTValue (n k m : ℕ) : Prop :=
  IsLeast {r : ℕ | IsCandidate n k r} m

/-- Greatest common divisor of the exponents of the prime divisors of `k`. -/
def exponentGCD (k : ℕ) : ℕ := k.primeFactors.gcd (k.factorization ·)

/-- Divide all prime exponents by their gcd and reconstruct the integer. -/
def primitiveBase (k : ℕ) : ℕ :=
  ∏ q ∈ k.primeFactors, q ^ (k.factorization q / exponentGCD k)

def eventualValue (k : ℕ) : ℕ := primitiveBase k ^ (exponentGCD k + 1)

private theorem exponentGCD_dvd (k q : ℕ) : exponentGCD k ∣ k.factorization q := by
  by_cases h : q ∈ k.primeFactors
  · exact Finset.gcd_dvd h
  · simp [Finsupp.notMem_support_iff.mp (show q ∉ k.factorization.support from h)]

theorem exponentGCD_pos {k : ℕ} (hk : 1 < k) : 0 < exponentGCD k := by
  have ha := (k.minFac_prime (by omega)).factorization_pos_of_dvd
    (by omega : k ≠ 0) k.minFac_dvd
  exact Nat.pos_of_dvd_of_pos (exponentGCD_dvd k k.minFac) ha

theorem primitiveBase_pow {k : ℕ} (hk : 1 < k) : primitiveBase k ^ exponentGCD k = k := by
  calc
    primitiveBase k ^ exponentGCD k =
        ∏ q ∈ k.primeFactors, (q ^ (k.factorization q / exponentGCD k)) ^ exponentGCD k :=
      (Finset.prod_pow _ _ _).symm
    _ = ∏ q ∈ k.primeFactors, q ^ k.factorization q := by
      apply Finset.prod_congr rfl
      intro q _
      rw [← pow_mul, Nat.div_mul_cancel (exponentGCD_dvd k q)]
    _ = k := Nat.prod_factorization_pow_eq_self (by omega)

private theorem primitiveBase_gt_one {k : ℕ} (hk : 1 < k) : 1 < primitiveBase k := by
  have h := primitiveBase_pow hk
  by_contra! hle
  have h' : primitiveBase k ^ exponentGCD k ≤ 1 ^ exponentGCD k :=
    Nat.pow_le_pow_left hle _
  simp [h] at h'
  omega

theorem valuation_equation {k m c x y p : ℕ} (hk : 0 < k) (hm : 0 < m)
    (heq : k ^ x * m ^ y = c ^ p) (i : ℕ) :
    (x : ZMod p) * (k.factorization i : ℕ) + (y : ZMod p) * (m.factorization i : ℕ) = 0 := by
  have hf := congrArg Nat.factorization heq
  rw [Nat.factorization_mul (pow_ne_zero _ hk.ne') (pow_ne_zero _ hm.ne'),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at hf
  have he : x * k.factorization i + y * m.factorization i = p * c.factorization i := by
    simpa using congrArg (fun f : ℕ →₀ ℕ => f i) hf
  simpa using congrArg (fun n : ℕ => (n : ZMod p)) he

/-- Any candidate has pairwise proportional valuation coordinates modulo the prime. -/
theorem candidate_minors {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hm : IsCandidate p k m) (q t : ℕ) :
    (k.factorization q * m.factorization t) % p =
      (m.factorization q * k.factorization t) % p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hkm, c, x, y, _, _, _, hy, hyp, heq⟩ := hm
  have hval := valuation_equation hk (by omega : 0 < m) heq
  have hy' : (y : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hy hyp ((CharP.cast_eq_zero_iff (ZMod p) p y).mp h)
  have hz : (y : ZMod p) *
      ((k.factorization q : ZMod p) * m.factorization t -
        (m.factorization q : ZMod p) * k.factorization t) = 0 := by
    linear_combination (k.factorization q : ZMod p) * hval t - (k.factorization t : ZMod p) * hval q
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa only [Nat.cast_mul] using sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy')

theorem valuation_le_log {n M : ℕ} (hn : 0 < n) (hnM : n ≤ M) (q : ℕ) :
    n.factorization q ≤ Nat.log 2 M := by
  by_cases hq : q.Prime
  · apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hq.two_le _).trans
      ((Nat.le_of_dvd hn ((hq.pow_dvd_iff_le_factorization hn.ne').2 le_rfl)).trans hnM)
  · simp [Nat.factorization_eq_zero_of_not_prime n hq]

/-- Vanishing integer minors force the second number to be a power of the primitive base.
Taking a gcd recovers its integer exponent. -/
theorem eq_primitiveBase_pow_of_minors {k m : ℕ} (hk : 1 < k) (hm : 0 < m)
    (h : ∀ q t, k.factorization q * m.factorization t =
      m.factorization q * k.factorization t) :
    m = primitiveBase k ^ (k.primeFactors.gcd (m.factorization ·)) := by
  let e := k.primeFactors.gcd (m.factorization ·)
  have hd := exponentGCD_pos hk
  have hg := primitiveBase_gt_one hk
  apply Nat.eq_of_factorization_eq hm.ne' (pow_ne_zero _ (by omega))
  intro q
  have hscale : k.factorization q * e = m.factorization q * exponentGCD k := by
    have H := congrArg (fun f : ℕ → ℕ => k.primeFactors.gcd f) (funext (h q))
    simpa only [Finset.gcd_mul_left, normalize_eq, e, exponentGCD] using H
  have hroot : exponentGCD k * (primitiveBase k).factorization q = k.factorization q := by
    simpa [Nat.factorization_pow] using congrArg (fun n : ℕ => n.factorization q) (primitiveBase_pow hk)
  rw [← hroot] at hscale
  rw [Nat.factorization_pow]
  change m.factorization q = e * (primitiveBase k).factorization q
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    exponentGCD k * m.factorization q = m.factorization q * exponentGCD k := Nat.mul_comm _ _
    _ = exponentGCD k * (primitiveBase k).factorization q * e := hscale.symm
    _ = exponentGCD k * (e * (primitiveBase k).factorization q) := by ac_rfl

theorem next_power_candidate {p d g : ℕ} (hg : 1 < g) (hd : 0 < d)
    (hp : d + 1 < p) : IsCandidate p (g ^ d) (g ^ (d+1)) := by
  refine ⟨(Nat.pow_lt_pow_iff_right hg).2 (by omega), g ^ d, p - (d+1), d,
    Nat.pow_pos (by omega), by omega, by omega, hd, by omega, ?_⟩
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  calc
    d * (p - (d + 1)) + (d + 1) * d = d * ((p - (d+1)) + (d+1)) := by ring
    _ = d * p := by rw [Nat.sub_add_cancel (by omega)]

/-- The corrected eventual minimum, with an explicit sufficient bound on the prime. -/
theorem eventual_minimum {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hsize : max (exponentGCD k + 1) ((Nat.log 2 (eventualValue k)) ^ 2) < p) :
    IsTValue p k (eventualValue k) := by
  have hg := primitiveBase_gt_one hk
  have hd := exponentGCD_pos hk
  obtain ⟨hpd, hpD⟩ := max_lt_iff.mp hsize
  have hM : IsCandidate p k (eventualValue k) := by
    simpa only [primitiveBase_pow hk, eventualValue] using next_power_candidate hg hd hpd
  refine ⟨hM, ?_⟩
  intro m hm
  change IsCandidate p k m at hm
  by_contra! hsmall
  have hkm := hm.1
  have hK (q) := valuation_le_log (by omega : 0 < k) hM.1.le q
  have hB (q) := valuation_le_log (by omega : 0 < m) hsmall.le q
  have minors (q t : ℕ) :
      k.factorization q * m.factorization t = m.factorization q * k.factorization t := by
    have h₁ := (Nat.mul_le_mul (hK q) (hB t)).trans_lt (by simpa [pow_two] using hpD)
    have h₂ := (Nat.mul_le_mul (hB q) (hK t)).trans_lt (by simpa [pow_two] using hpD)
    simpa only [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using candidate_minors hp (by omega) hm q t
  have hme := eq_primitiveBase_pow_of_minors hk (by omega) minors
  rw [← primitiveBase_pow hk] at hkm
  unfold eventualValue at hsmall
  rw [hme] at hkm hsmall
  have hlower := (Nat.pow_lt_pow_iff_right hg).1 hkm
  have hupper := (Nat.pow_lt_pow_iff_right hg).1 hsmall
  omega

end OeisA343881
