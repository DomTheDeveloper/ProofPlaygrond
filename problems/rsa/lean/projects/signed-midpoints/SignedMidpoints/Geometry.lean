import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic

namespace SignedMidpoints

def midpoint (N k : ℕ) := (Nat.sqrt N + 2^k) / 2
def logCut (N k : ℕ) := Nat.sqrt N + Nat.sqrt (2^k-1-Nat.sqrt N)
def nextLogCut (N k : ℕ) :=
  let D := 2^k-1-Nat.sqrt N
  Nat.sqrt N + Nat.sqrt ((Nat.sqrt D+1)*D)
def halfFloor (N x : ℕ) := (x*x+N)/(2*x)

theorem fermat (h d : ℤ) : (h+d)*(h-d) = h^2-d^2 := by ring
theorem multipliedFermat (a b p q : ℤ) :
    (a*p+b*q)^2-4*(a*b)*(p*q) = (a*p-b*q)^2 := by ring
theorem comparison (p q t : ℤ) :
    t*(p+q)-(t*t+p*q) = (p-t)*(t-q) := by ring
theorem right_iff (p q t : ℤ) (hq : q<t) :
    t*(p+q)>t*t+p*q ↔ p>t := by
  have e := comparison p q t
  constructor
  · intro h; by_contra! z
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (sub_nonneg.mpr hq.le)]
  · intro h; nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

/-- An empty interval of integer half-sums excludes the whole left branch. -/
theorem empty_left (p q h r g : ℤ) (hs : p+q=2*h) (hpq : q≤p)
    (hh : 0≤h) (hr : 0≤r) (hg : 0<g)
    (hN : r^2<p*q) (hole : g*g+p*q<2*g*(r+1)) : g<p := by
  have hsq : p*q ≤ h^2 := by nlinarith [sq_nonneg (p-q), congrArg (fun x : ℤ => x^2) hs]
  have hmin : r+1≤h := by
    by_contra! hc
    have le : h≤r := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤r+h by omega)]
  by_contra! hc
  have hq : q≤g := le_trans hpq hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hq),
    mul_nonneg hg.le (sub_nonneg.mpr hmin)]

theorem modular_veto {N h m : ℤ}
    (noRoot : ∀ z : ℤ, ¬ (h^2-N) ≡ z^2 [ZMOD m]) :
    ¬ ∃ z : ℤ, h^2-N=z^2 := by
  rintro ⟨z,e⟩; exact noRoot z (e ▸ Int.ModEq.refl _)

theorem window_margin (p t l u d : ℤ) (outside : p≤l ∨ u≤p)
    (left : d≤t-l) (right : d≤u-t) : d≤|p-t| := by
  rcases outside with h|h
  · have := neg_le_abs (p-t); omega
  · have := le_abs_self (p-t); omega

theorem complete_periods (width period : ℕ) :
    width/period*period ≤ width := Nat.div_mul_le_self width period

theorem rounded_sign_conflict {a b c d : ℤ} (law : a*b*c*d=1)
    (observed : a=1 ∧ b=1 ∧ c= -1 ∧ d=1) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := observed; norm_num at law

theorem discriminant_square : (-8:ℤ)*(-15)*(-20)*(-24)=240^2 := by decide
theorem toy_branch : 53*43=2279 ∧ 53<midpoint 2279 6 := by unfold midpoint; decide +kernel
theorem lattice_zero {v m : ℤ} (hm : 0<m) (small : |v|<m) (div : m ∣ v) : v=0 := by
  obtain ⟨j,rfl⟩ := div
  rcases lt_trichotomy j 0 with neg|zero|pos
  · have h := (abs_lt.mp small).1
    nlinarith [mul_nonneg hm.le (show 0≤ -1-j by omega)]
  · simp [zero]
  · have h := (abs_lt.mp small).2
    nlinarith [mul_nonneg hm.le (show 0≤j-1 by omega)]

/-- A failed gcd excludes division of M by r-1 for every prime factor r. -/
theorem pollard_obstruction {r N a M : ℕ} (pr : r.Prime) (rn : r ∣ N)
    (cop : a.Coprime r) (g : Nat.gcd (a^M-1) N=1) (apos : 0<a) :
    ¬ (r-1 ∣ M) := by
  rintro ⟨j,rfl⟩
  have h := (Nat.ModEq.pow_card_sub_one_eq_one pr cop).pow j
  rw [← pow_mul, one_pow] at h
  have h1 : 1≤a^((r-1)*j) := Nat.one_le_pow _ _ apos
  have hd : r ∣ a^((r-1)*j)-1 := (Nat.modEq_iff_dvd' h1).mp h.symm
  have h2 := Nat.dvd_gcd hd rn
  rw [g] at h2
  exact pr.not_dvd_one h2
end SignedMidpoints
namespace SignedMidpoints
theorem quadratic_exclusion (p q N t R B a b c k s : ℤ)
    (prod : p*q=N) (large : R<p) (pos : 0<p) (radius : 0≤B)
    (cert : a*t^2-b*t+c=k*N) (size : |a| *B^2+|b| *B+|c|≤R)
    (disc : b^2-4*a*c<0 ∨ (0≤s ∧ s^2<b^2-4*a*c ∧ b^2-4*a*c<(s+1)^2)) :
    B< |p-t| := by
  by_contra! small
  let x := p-t
  have hx : |x|≤B := small
  have hd : p ∣ a*x^2+b*x+c := by
    use a*(x-t)+b+k*q
    dsimp [x]; rw [← prod] at cert; linear_combination cert
  have est : |a*x^2+b*x+c|≤|a| *B^2+|b| *B+|c| := calc
    _ ≤ |a*x^2+b*x| +|c| := abs_add_le .. 
    _ ≤ (|a*x^2| +|b*x|)+|c| := by grw [abs_add_le]
    _ ≤ _ := by rw [abs_mul,abs_mul,abs_pow]; gcongr
  have zero := lattice_zero pos (lt_of_le_of_lt (est.trans size) large) hd
  have e : (2*a*x+b)^2=b^2-4*a*c := by nlinarith [congrArg (fun z : ℤ => 4*a*z) zero]
  rcases disc with h|⟨hs,h1,h2⟩
  · nlinarith [sq_nonneg (2*a*x+b)]
  · let z := |2*a*x+b|
    have hz : 0≤z := abs_nonneg _
    have ez : z^2=b^2-4*a*c := by simpa [z,sq_abs] using e
    by_cases h : z≤s
    · nlinarith [mul_nonneg (show 0≤s-z by omega) (show 0≤s+z by omega)]
    · nlinarith [mul_nonneg (show 0≤z-(s+1) by omega) (show 0≤z+s+1 by omega)]
end SignedMidpoints
