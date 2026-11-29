import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Budget

/-- A single CRT row can earn independent multiplicities for a factor of N and
    for the part of an auxiliary modulus at which a quadratic hint is correct. -/
theorem mixed_row {p A N M g f h z w : ℤ} {s t a b : ℕ}
    (pn : p ∣ N) (am : A ∣ M) (pg : p ∣ g) (af : A ∣ f) (cop : IsCoprime p A)
    (ha : a≤s) (hb : b≤t) (left : N^a ∣ h-g^a*z) (right : M^b ∣ h-f^b*w) :
    p^s*A^t ∣ N^(s-a)*M^(t-b)*h := by
  have pa : p^a ∣ h := by
    have h₁ := (pow_dvd_pow_of_dvd pn a).trans left
    have h₂ := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pg a) z
    simpa using dvd_add h₁ h₂
  have ab : A^b ∣ h := by
    have h₁ := (pow_dvd_pow_of_dvd am b).trans right
    have h₂ := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd af b) w
    simpa using dvd_add h₁ h₂
  have ps : p^s ∣ N^(s-a)*h := by
    have he := mul_dvd_mul (pow_dvd_pow_of_dvd pn (s-a)) pa
    rwa [← pow_add, Nat.sub_add_cancel ha] at he
  have at' : A^t ∣ M^(t-b)*h := by
    have he := mul_dvd_mul (pow_dvd_pow_of_dvd am (t-b)) ab
    rwa [← pow_add, Nat.sub_add_cancel hb] at he
  apply (cop.pow_left.pow_right).mul_dvd
  · convert dvd_mul_of_dvd_left ps (M^(t-b)) using 1 <;> ring
  · simpa [mul_assoc] using dvd_mul_of_dvd_right at' (N^(s-a))

def eval (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+x*eval x cs

def weight (X : ℕ) : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs+X*weight X cs

theorem eval_bound (cs : List ℤ) {x : ℤ} {X : ℕ} (hx : x.natAbs≤X) :
    (eval x cs).natAbs ≤ weight X cs := by
  induction cs with
  | nil => simp [eval,weight]
  | cons c cs ih =>
    apply (Int.natAbs_add_le ..).trans
    simpa [weight,Int.natAbs_mul] using Nat.add_le_add_left (Nat.mul_le_mul hx ih) c.natAbs

/-- Every integer linear combination of good rows vanishes at the true root
    as soon as its weighted size is smaller than the guaranteed divisor. -/
theorem short_zero {x m : ℤ} {X : ℕ} (cs : List ℤ) (hx : x.natAbs≤X)
    (div : m ∣ eval x cs) (small : weight X cs<m.natAbs) : eval x cs=0 := by
  by_contra hn
  exact (Nat.not_le_of_gt ((eval_bound cs hx).trans_lt small)) (Int.natAbs_le_of_dvd_ne_zero div hn)

theorem sum_rows {m : ℤ} (rs : List (ℤ × ℤ)) (ok : ∀ r∈rs, m ∣ r.2) :
    m ∣ (rs.map (fun r => r.1*r.2)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply dvd_add (dvd_mul_of_dvd_right (ok r (by simp)) r.1)
    exact ih (fun a ha => ok a (by simp [ha]))

end Budget
