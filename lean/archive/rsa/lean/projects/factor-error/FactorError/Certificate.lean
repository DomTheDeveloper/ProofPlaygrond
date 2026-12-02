import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FactorError.Certificate
/-- Coefficients in ascending degree, evaluated by Horner's rule. -/
def eval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::cs, x => a+x*eval cs x

def add : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)::add as bs

theorem eval_add (as bs : List ℤ) (x : ℤ) : eval (add as bs) x=eval as x+eval bs x := by
  induction as generalizing bs with
  | nil => simp [add,eval]
  | cons a as ih => cases bs <;> simp [add,eval,ih] <;> ring

def scale (s : ℤ) (cs : List ℤ) := cs.map (s*·)
theorem eval_scale (s : ℤ) (cs : List ℤ) (x : ℤ) : eval (scale s cs) x=s*eval cs x := by
  induction cs with
  | nil => simp [scale,eval]
  | cons a cs ih => simp [scale,eval] at ih ⊢; rw [ih]; ring

def affine (z s : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::cs =>
    let t := affine z s cs
    add [a] (add (scale z t) (0::scale s t))

theorem eval_affine (z s : ℤ) (cs : List ℤ) (x : ℤ) :
    eval (affine z s cs) x=eval cs (z+s*x) := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp only [affine,eval_add,eval,eval_scale,ih]; ring

def monomial : ℕ → List ℤ
  | 0 => [1]
  | m+1 => 0::monomial m

theorem eval_monomial (m : ℕ) (x : ℤ) : eval (monomial m) x=x^m := by
  induction m <;> simp [monomial,eval,pow_succ, *] <;> ring

def divisible (N : ℤ) : ℕ → List ℤ → Bool
  | _, [] => true
  | m, c::cs => decide (N^m ∣ c) && divisible N (m-1) cs

theorem eval_divisible {N d : ℤ} (hd : d ∣ N) (m : ℕ) (cs : List ℤ)
    (valid : divisible N m cs = true) : d^m ∣ eval cs d := by
  induction cs generalizing m with
  | nil => simp [eval]
  | cons c cs ih =>
    simp only [divisible,Bool.and_eq_true,decide_eq_true_eq] at valid
    cases m with
    | zero => simp
    | succ m =>
      have hc := (pow_dvd_pow_of_dvd hd (m+1)).trans valid.1
      have ht := mul_dvd_mul_left d (ih m (by simpa using valid.2))
      exact Int.dvd_add hc (by simpa only [pow_succ'] using ht)

def noRoot (m : ℕ) (cs : List ℤ) :=
  (List.range m).all fun i => decide (eval cs (i:ℤ) % (m:ℤ) ≠ 0)

theorem eval_congr {m x y : ℤ} (h : x ≡ y [ZMOD m]) (cs : List ℤ) :
    eval cs x ≡ eval cs y [ZMOD m] := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact (Int.ModEq.refl a).add (h.mul ih)

theorem nowhere_zero {m : ℕ} (hm : 0<m) {cs : List ℤ} (h : noRoot m cs=true) (x : ℤ) :
    eval cs x ≠ 0 := by
  have mpos : 0 < (m:ℤ) := by exact_mod_cast hm
  let i := (x%(m:ℤ)).toNat
  have ei : (i:ℤ)=x%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ mpos.ne')
  have ilt : i<m := by exact_mod_cast (show (i:ℤ)<(m:ℤ) by rw [ei]; exact Int.emod_lt_of_pos _ mpos)
  have test := (List.all_eq_true.mp h) i (List.mem_range.mpr ilt)
  simp only [decide_eq_true_eq,ei] at test
  have he : x%(m:ℤ) ≡ x [ZMOD (m:ℤ)] := by simp [Int.ModEq]
  intro e; apply test
  change eval cs (x%(m:ℤ)) % (m:ℤ) = 0
  have c := eval_congr he cs
  simpa only [Int.ModEq,e,Int.zero_emod] using c

/-- Conservative lower bound for a polynomial on all integers of [0,W]. -/
def lower (W : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+min 0 (W*lower W cs)

theorem lower_sound (cs : List ℤ) {W t : ℤ} (ht : 0≤t) (hu : t≤W) :
    lower W cs ≤ eval cs t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [lower,eval,add_le_add_iff_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih ht)
    rcases le_total 0 (lower W cs) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg ht h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu h)

def segment (cs : List ℤ) (l u : ℤ) :=
  decide (0<lower (u-l) (affine l 1 cs)) || decide (0<lower (u-l) (affine u (-1) cs))

theorem segment_sound {cs : List ℤ} {l u x : ℤ} (h : segment cs l u=true)
    (lo : l≤x) (hi : x≤u) : 0<eval cs x := by
  simp only [segment,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · have t := h.trans_le (lower_sound _ (by omega : 0≤x-l) (by omega))
    simpa only [eval_affine,one_mul,add_sub_cancel] using t
  · have t := h.trans_le (lower_sound _ (by omega : 0≤u-x) (by omega))
    convert t using 1 <;> rw [eval_affine] <;> congr 1 <;> ring

def positive (cs : List ℤ) (l u : ℤ) : ℕ → Bool
  | 0 => segment cs l u
  | k+1 => segment cs l u || (positive cs l ((l+u)/2) k && positive cs ((l+u)/2) u k)

theorem positive_sound {cs : List ℤ} (k : ℕ) {l u x : ℤ}
    (h : positive cs l u k=true) (lo : l≤x) (hi : x≤u) : 0<eval cs x := by
  induction k generalizing l u with
  | zero => exact segment_sound h lo hi
  | succ k ih =>
    simp only [positive,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with s|⟨a,b⟩
    · exact segment_sound s lo hi
    · rcases le_total x ((l+u)/2) with q|q
      · exact ih a lo q
      · exact ih b q hi

def accepted (N P l u : ℤ) (m modulus depth : ℕ) (cs : List ℤ) : Bool :=
  let base := affine P 1 (monomial m)
  decide (0<modulus) && divisible N m (affine (-P) 1 cs) && noRoot modulus cs &&
    positive (add base cs) l u depth && positive (add base (scale (-1) cs)) l u depth

theorem exclusion {N P l u : ℤ} {m modulus depth : ℕ} {cs : List ℤ}
    (h : accepted N P l u m modulus depth cs=true) {x : ℤ} (lo : l≤x) (hi : x≤u) :
    ¬ (P+x ∣ N) := by
  intro hd
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm,div⟩,nz⟩,plus⟩,minus⟩ := h
  have dh := eval_divisible hd m _ div
  rw [eval_affine,one_mul,neg_add_cancel_left] at dh
  have neq := nowhere_zero hm nz x
  have p := positive_sound depth plus lo hi
  have n := positive_sound depth minus lo hi
  simp only [eval_add,eval_affine,eval_monomial,eval_scale,one_mul,neg_one_mul] at p n
  rcases lt_or_gt_of_ne neq with neg|pos
  · have b := Int.le_of_dvd (by omega : 0 < -eval cs x) (Int.dvd_neg.mpr dh)
    omega
  · have b := Int.le_of_dvd pos dh
    omega
end FactorError.Certificate
