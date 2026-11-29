module

public import SawtoothRegulator.Base

@[expose] public section

namespace SawtoothRegulator.IntervalCertificate

/-- Coefficients are in ascending order. -/
def eval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::cs, x => a+x*eval cs x

def budget : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::cs, B => |a|+B*budget cs B

theorem budget_nonneg (cs : List ℤ) {B : ℤ} (hB : 0≤B) : 0≤budget cs B := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact add_nonneg (abs_nonneg _) (mul_nonneg hB ih)

theorem absolute_bound (cs : List ℤ) {x B : ℤ} (h : |x|≤B) : |eval cs x|≤budget cs B := by
  induction cs with
  | nil => simp [eval,budget]
  | cons a cs ih =>
    simp only [eval,budget]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul h ih (abs_nonneg _) ((abs_nonneg x).trans h)) _

/-- Remainder and quotient on dividing by (X+M). A trailing zero is harmless. -/
def synthetic (M : ℤ) : List ℤ → ℤ × List ℤ
  | [] => (0,[])
  | a::cs => let (r,q) := synthetic M cs; (a-M*r,r::q)

theorem synthetic_identity (cs : List ℤ) (M x : ℤ) :
    eval cs x = (synthetic M cs).1+(x+M)*eval (synthetic M cs).2 x := by
  induction cs with
  | nil => simp [eval,synthetic]
  | cons a cs ih =>
    simp only [eval,synthetic]
    rw [ih]; ring

def divCheck (N M : ℤ) : ℕ → List ℤ → Bool
  | 0, _ => true
  | e+1, cs => let (r,q) := synthetic M cs
               decide (N^(e+1) ∣ r) && divCheck N M e q

theorem divides_eval (N p M : ℤ) (hp : p∣N) (cs : List ℤ) (e : ℕ)
    (h : divCheck N M e cs=true) : p^e ∣ eval cs (p-M) := by
  induction e generalizing cs with
  | zero => simp
  | succ e ih =>
    simp only [divCheck, Bool.and_eq_true,decide_eq_true_eq] at h
    have coeff := (pow_dvd_pow_of_dvd hp (e+1)).trans h.1
    obtain ⟨k,hk⟩ := ih _ h.2
    rw [synthetic_identity cs M (p-M), sub_add_cancel, hk]
    apply dvd_add coeff
    refine ⟨k, ?_⟩; ring

def rowCheck (N M B : ℤ) (e : ℕ) (cs : List ℤ) : Bool :=
  divCheck N M e cs && decide ((budget cs B)^2 < N^e)

theorem small_zero {N p M B : ℤ} (hp : p∣N) (hpos : 0<p) (hN : 0≤N)
    (large : N≤p^2) (hx : |p-M|≤B) {cs : List ℤ} {e : ℕ}
    (hc : rowCheck N M B e cs=true) : eval cs (p-M)=0 := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hdiv := divides_eval N p M hp cs e hc.1
  have habs := absolute_bound cs hx
  have hpow : N^e≤(p^e)^2 := by
    calc N^e ≤ (p^2)^e := pow_le_pow_left₀ hN large e
         _ = (p^e)^2 := by rw [← pow_mul, ← pow_mul]; ring
  have bound : budget cs B < p^e := by
    have bk := hc.2.trans_le hpow
    have pos : 0<p^e := pow_pos hpos _
    nlinarith [sq_nonneg (budget cs B-p^e),budget_nonneg cs ((abs_nonneg _).trans hx)]
  have hsmall := habs.trans_lt bound
  rw [abs_lt] at hsmall
  exact zero_of_short_multiple (pow_pos hpos _) hdiv hsmall.1 hsmall.2

theorem eval_modEq (cs : List ℤ) {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    eval cs x ≡ eval cs y [ZMOD m] := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact (Int.ModEq.refl _).add (h.mul ih)

def excludesEveryResidue (m : ℕ) (rows : List (List ℤ)) : Bool :=
  (List.range m).all fun i => rows.any fun cs => decide (eval cs i % (m:ℤ) ≠ 0)

/-- All hypotheses on the polynomial certificate itself are executable Boolean checks. -/
theorem exclude {N M B p : ℤ} {e m : ℕ} (rows : List (List ℤ)) (hm : 0<m)
    (hp : p∣N) (hpos : 0<p) (hN : 0≤N) (large : N≤p^2)
    (checked : (rows.all (rowCheck N M B e))=true)
    (modular : excludesEveryResidue m rows=true) : ¬|p-M|≤B := by
  intro hband
  let z := (p-M)%(m:ℤ)
  have hm' : (0:ℤ)<m := by exact_mod_cast hm
  have nonneg : 0≤z := Int.emod_nonneg _ (by omega)
  have hi : z<(m:ℤ) := Int.emod_lt_of_pos _ hm'
  have cast_z : (z.toNat:ℤ)=z := Int.toNat_of_nonneg nonneg
  have mem : z.toNat ∈ List.range m := List.mem_range.mpr (by omega)
  have witnessed := List.all_eq_true.mp modular _ mem
  obtain ⟨cs,cs_mem,nonzero⟩ := List.any_eq_true.mp witnessed
  have hz := small_zero hp hpos hN large hband (List.all_eq_true.mp checked cs cs_mem)
  have cong : (p-M) ≡ (z.toNat:ℤ) [ZMOD (m:ℤ)] := by
    rw [cast_z]; change _ % _ = ((_ % _) % _); simp [z]
  have eq := eval_modEq cs cong
  rw [hz] at eq
  change 0%(m:ℤ)=_ at eq
  simp only [Int.zero_emod] at eq
  exact (of_decide_eq_true nonzero) eq.symm

end SawtoothRegulator.IntervalCertificate
