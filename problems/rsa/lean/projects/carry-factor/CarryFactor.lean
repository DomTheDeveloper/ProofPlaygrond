import FactoringLean.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

namespace CarryFactor

/-- A finite multiplication-column transcript. The terminal incoming carry is zero. -/
inductive Columns : ℕ → List ℕ → List ℕ → List ℕ → Prop
  | nil : Columns 0 [] [] []
  | cons {c a b k : ℕ} {as bs ks : List ℕ} (step : a + c = b + 2*k)
      (tail : Columns k as bs ks) : Columns c (a::as) (b::bs) (k::ks)
  | flush {c b k : ℕ} {bs ks : List ℕ} (step : c = b + 2*k)
      (tail : Columns k [] bs ks) : Columns c [] (b::bs) (k::ks)

private theorem flush_exists (c : ℕ) :
    ∃ ds ks, Columns c [] ds ks ∧ ∀ b ∈ ds, b < 2 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc : c = 0
    · subst c
      exact ⟨[],[],Columns.nil,by simp⟩
    · have hk : c / 2 < c := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨ds,ks,ht,hb⟩ := ih _ hk
      refine ⟨c%2::ds,c/2::ks,Columns.flush (by omega) ht, ?_⟩
      simpa only [List.forall_mem_cons] using And.intro (Nat.mod_lt c (by decide : 0 < 2)) hb

theorem columns_exist (as : List ℕ) (c : ℕ) :
    ∃ ds ks, Columns c as ds ks ∧ ∀ b ∈ ds, b < 2 := by
  induction as generalizing c with
  | nil => exact flush_exists c
  | cons a as ih =>
    obtain ⟨ds,ks,ht,hb⟩ := ih ((a+c)/2)
    refine ⟨(a+c)%2::ds,(a+c)/2::ks,Columns.cons (by omega) ht, ?_⟩
    simpa only [List.forall_mem_cons] using And.intro (Nat.mod_lt (a+c) (by decide : 0 < 2)) hb

def pack {R : Type*} [Semiring R] (x : R) : List ℕ → R
  | [] => 0
  | a :: as => (a : R) + x * pack x as

def addColumns : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::addColumns as bs

def convolution : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a::as, bs => addColumns (bs.map (a * ·)) (0::convolution as bs)

theorem pack_add {R : Type*} [CommSemiring R] (x : R) (as bs : List ℕ) :
    pack x (addColumns as bs) = pack x as + pack x bs := by
  induction as generalizing bs with
  | nil => simp [pack, addColumns]
  | cons a as ih =>
    cases bs with
    | nil => simp [pack, addColumns]
    | cons b bs =>
      simp only [pack, addColumns, Nat.cast_add, ih]
      ring

theorem pack_scale {R : Type*} [CommSemiring R] (x : R) (a : ℕ) (bs : List ℕ) :
    pack x (bs.map (a * ·)) = (a : R) * pack x bs := by
  induction bs with
  | nil => simp [pack]
  | cons b bs ih =>
    simp only [List.map_cons, pack, Nat.cast_mul, ih]
    ring

theorem pack_convolution {R : Type*} [CommSemiring R] (x : R) (as bs : List ℕ) :
    pack x (convolution as bs) = pack x as * pack x bs := by
  induction as with
  | nil => simp [convolution, pack]
  | cons a as ih =>
    simp only [convolution, pack_add, pack_scale, pack, Nat.cast_zero, zero_add, ih]
    ring

/-- Coefficientwise carrying telescopes in any commutative ring. -/
theorem carry_identity {R : Type*} [CommRing R] (x : R)
    {c : ℕ} {raw digits outgoing : List ℕ} (h : Columns c raw digits outgoing) :
    pack x raw + (c : R) = pack x digits + (2-x) * pack x outgoing := by
  induction h with
  | nil => simp [pack]
  | @cons c a b k as bs ks step tail ih =>
    have hstep := congrArg (fun z : ℕ => (z : R)) step
    push_cast at hstep
    simp only [pack]
    linear_combination hstep + x * ih
  | @flush c b k bs ks step tail ih =>
    have hstep := congrArg (fun z : ℕ => (z : R)) step
    push_cast at hstep
    simp only [pack] at ih ⊢
    linear_combination hstep + x * ih

theorem integer_factor_polynomials {a b digits outgoing : List ℕ}
    (h : Columns 0 (convolution a b) digits outgoing) :
    pack (Polynomial.X : Polynomial ℤ) a * pack Polynomial.X b =
      pack Polynomial.X digits + (2-Polynomial.X)*pack Polynomial.X outgoing := by
  simpa only [Nat.cast_zero, add_zero, pack_convolution] using
    carry_identity (Polynomial.X : Polynomial ℤ) h

theorem output_exists (a b : List ℕ) :
    ∃ ds ks, Columns 0 (convolution a b) ds ks ∧
      (∀ bit ∈ ds, bit < 2) ∧ pack (2:ℤ) a * pack 2 b = pack 2 ds := by
  obtain ⟨ds,ks,ht,hb⟩ := columns_exist (convolution a b) 0
  refine ⟨ds,ks,ht,hb, ?_⟩
  simpa [pack_convolution] using carry_identity (2:ℤ) ht

theorem example_143 :
    Columns 0 (convolution [1,1,0,1] [1,0,1,1])
      [1,1,1,1,0,0,0,1] [0,0,0,1,1,1,1,0] := by
  change Columns 0 [1,1,1,3,1,1,1] _ _
  repeat' apply Columns.cons (by decide)
  exact Columns.flush (by decide) Columns.nil

/-- A polynomial identity for the bit-parity decoder over F2. -/
theorem carry_parity_polynomial {raw digits outgoing : List ℕ}
    (h : Columns 0 raw digits outgoing) :
    pack (Polynomial.X : Polynomial (ZMod 2)) raw =
      pack Polynomial.X digits + Polynomial.X * pack Polynomial.X outgoing := by
  let x : Polynomial (ZMod 2) := Polynomial.X
  have h' := carry_identity x h
  have hz : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hn : -x = x := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, hz, zero_mul]
  simpa [x, hz, show -Polynomial.X = (Polynomial.X : Polynomial (ZMod 2)) from hn] using h'

/-- Packed factor digits multiply to the public digits corrected by incoming parities. -/
theorem factor_polynomials {a b digits outgoing : List ℕ}
    (h : Columns 0 (convolution a b) digits outgoing) :
    pack (Polynomial.X : Polynomial (ZMod 2)) a * pack Polynomial.X b =
      pack Polynomial.X digits + Polynomial.X * pack Polynomial.X outgoing := by
  rw [← pack_convolution]
  exact carry_parity_polynomial h

/-- Gcd-normalized equal products have complementary factors. -/
theorem coprime_swap {R : Type*} [CommRing R] [IsDomain R] {A B Q S : R}
    (hB : B ≠ 0) (hco : IsCoprime B A) (h : A*Q = B*S) :
    ∃ T, Q = B*T ∧ S = A*T := by
  have hd : B ∣ A*Q := ⟨S,h⟩
  obtain ⟨T,hT⟩ := hco.dvd_of_dvd_mul_left hd
  refine ⟨T,hT, mul_left_cancel₀ hB ?_⟩
  rw [← h, hT]
  ring

theorem column_parity {raw incoming digit outgoing : ℕ}
    (h : raw + incoming = digit + 2*outgoing) :
    (raw + incoming) % 2 = digit % 2 := by omega

/-- Candidate integer factors are verified before return. -/
def checkDivisor (N p : ℕ) : Option (ℕ × ℕ) :=
  if 1 < p ∧ p < N ∧ p ∣ N then some (p, N/p) else none

theorem checkDivisor_sound {N p a b : ℕ}
    (h : checkDivisor N p = some (a,b)) : 1 < a ∧ a < N ∧ a*b = N := by
  unfold checkDivisor at h
  split at h
  next hp =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj h
    exact ⟨hp.1,hp.2.1, Nat.mul_div_cancel' hp.2.2⟩
  next => contradiction

/-- A two-digit radix exposes one scalar carry; all quantities are natural. -/
theorem radix_trace {B a b : ℕ} (hB : 0 < B) :
    ((B+a)*(B+b))/B + B = (B+a)+(B+b)+(a*b)/B := by
  rw [show (B+a)*(B+b) = a*b + (B+a+b)*B by ring, Nat.add_mul_div_right _ _ hB]
  omega

theorem radix_cut {p q B a b t : ℕ} (hB : 0<B) (pa : p=B+a) (qb : q=B+b) :
    a*b/B ≤ t ↔ p*q+1+((p*q)/B+B) ≤ (p*q+1+p+q)+t := by
  have ht := radix_trace (a:=a) (b:=b) hB
  rw [← pa, ← qb] at ht
  omega

/-- Exact integer square-root completion from the coarse radix carry. -/
theorem radix_decode {p q B a b : ℕ} (horder : q≤p) (hB : 0<B)
    (pa : p=B+a) (qb : q=B+b) :
    let S := (p*q)/B+B-a*b/B
    (S+(S^2-4*(p*q)).sqrt)/2=p ∧ (S-(S^2-4*(p*q)).sqrt)/2=q := by
  have ht := radix_trace (a:=a) (b:=b) hB
  rw [← pa, ← qb] at ht
  dsimp only
  rw [show (p*q)/B+B-a*b/B = p+q by omega]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le horder
  rw [he]
  have hd : ((q+e)+q)^2-4*((q+e)*q) = e^2 := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hd,pow_two,Nat.sqrt_eq]
  constructor <;> omega

/-- The same scalar carry determines the earlier balanced Pascal-row statistic once
the nonnegative factor gap is fixed by the integer discriminant. -/
theorem radix_pascal {p q B a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (horder : q<p) (hbal : p<2*q) (hB : 0<B) (pa : p=B+a) (qb : q=B+b) :
    2*(FactoringLean.Row.support (p*q)).card + a*b/B =
      (p*q)/B+B+3*(p-q)+2 := by
  have ht := radix_trace (a:=a) (b:=b) hB
  rw [← pa, ← qb] at ht
  rw [FactoringLean.Row.support_count hp hq horder hbal]
  omega

/-- The data for a base-16 block construction. Nibbles are little-endian. -/
def collect {R : Type*} [Semiring R] (z : R) (f : Bool → R) : List Bool → R
  | [] => 0
  | b::bs => f b + z * collect z f bs

def smallU (b : Bool) : ℕ := if b then 3 else 0
def smallV (b : Bool) : ℕ := if b then 6 else 15

theorem fixed_cross_sum (bs : List Bool) :
    3 * collect 16 smallU bs + collect 16 smallV bs + 1 = 16 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [collect, smallU, smallV, Bool.false_eq_true, ite_false,
      ite_true, List.length_cons, pow_succ] <;> omega

/-- Congruence of the products after adding arbitrary high blocks to both factors. -/
theorem high_lifts (T U V a b : ℤ) (h : 3*U+V = T-1) :
    T^2 ∣ (1+T*U+T^2*a)*(3+T*V+T^2*b) - (3+T*(T-1)) := by
  refine ⟨U*V+3*a+b+T*(U*b+V*a)+T^2*a*b, ?_⟩
  linear_combination T * h

def U {R : Type*} [CommRing R] (x : R) (b : Bool) : R := if b then 1+x else 0
def V {R : Type*} [CommRing R] (x : R) (b : Bool) : R :=
  if b then x+x^2 else 1+x+x^2+x^3
def bitValue {R : Type*} [CommRing R] (b : Bool) : R := if b then 1 else 0

/-- Over any characteristic, the mask term differs from the tag by twice a polynomial. -/
theorem all_blocks {R : Type*} [CommRing R] (x : R) (bs : List Bool) :
    (1+x)*collect (x^4) (U x) bs + collect (x^4) (V x) bs +
      (x^2+x^3)*collect (x^4) bitValue bs =
    collect (x^4) (fun _ => 1+x+x^2+x^3) bs +
      2*(x+x^2)*collect (x^4) bitValue bs := by
  induction bs with
  | nil => simp [collect]
  | cons b bs ih =>
    cases b <;> simp only [collect, U, V, bitValue, Bool.false_eq_true, ite_false,
      ite_true] <;> linear_combination x^4 * ih

theorem masks_in_F2 (bs : List Bool) (x : Polynomial (ZMod 2)) :
    (1+x)*collect (x^4) (U x) bs + collect (x^4) (V x) bs +
      (x^2+x^3)*collect (x^4) bitValue bs =
    collect (x^4) (fun _ => 1+x+x^2+x^3) bs := by
  have hz : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  simpa [hz] using all_blocks x bs

def bitNat (b : Bool) : ℕ := if b then 1 else 0

theorem tag_unique (u v : List Bool) (hlen : u.length = v.length)
    (ht : collect 16 bitNat u = collect 16 bitNat v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have he : u.length = v.length := by simpa using hlen
      cases a <;> cases b <;> simp [collect, bitNat] at ht
      · exact congrArg (List.cons false) (ih v he (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih v he (by omega))

/-- Offset n corresponds to degree d=n+1. -/
def coprimeCount : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*coprimeCount n+2

def quadCount : ℕ → ℕ
  | 0 => 1
  | n+1 => 4*quadCount n+coprimeCount n+2

/-- The arithmetic closed forms for the two counting recurrences. -/
theorem closed_counts (n : ℕ) :
    3*coprimeCount n + 2 = 2*4^n ∧
    18*quadCount n + 8 = (3*(n+1)+23)*4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hc,hq⟩ := ih
    simp only [coprimeCount, quadCount, pow_succ]
    constructor
    · omega
    · nlinarith only [hc,hq]

/-- The monic gcd has constant term one, including the degree-zero case. -/
def allCoprime : ℕ → ℕ
  | 0 => 1
  | n+1 => coprimeCount n

def geometricSum (base : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base * geometricSum base v n + v n

theorem geometricSum_eq (base : ℕ) (v : ℕ → ℕ) (n : ℕ) :
    geometricSum base v n = ∑ j ∈ Finset.range n, base^(n-1-j)*v j := by
  induction n with
  | zero => simp [geometricSum]
  | succ n ih =>
    rw [geometricSum,ih,Finset.mul_sum,Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_mul]
    apply congrArg (· + v n)
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have he : n - j = n - 1 - j + 1 := by omega
    rw [he, pow_succ]
    ring

theorem gcd_convolution (n : ℕ) :
    allCoprime (n+1) + geometricSum 2 allCoprime (n+1) = 4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change coprimeCount n + geometricSum 2 allCoprime (n+1) = 4^n at ih
    change 4*coprimeCount n+2+(2*geometricSum 2 allCoprime (n+1)+coprimeCount n) = _
    rw [pow_succ]
    have hc := (closed_counts n).1
    omega

theorem quadruple_convolution (n : ℕ) :
    allCoprime (n+1) + geometricSum 4 allCoprime (n+1) = quadCount n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change coprimeCount n + geometricSum 4 allCoprime (n+1) = quadCount n at ih
    change 4*coprimeCount n+2+(4*geometricSum 4 allCoprime (n+1)+coprimeCount n) =
      4*quadCount n+coprimeCount n+2
    omega

theorem quadruple_closed_sum (n : ℕ) :
    18*(allCoprime (n+1) + ∑ j ∈ Finset.range (n+1), 4^(n-j)*allCoprime j)+8 =
      (3*(n+1)+23)*4^n := by
  have hg := geometricSum_eq 4 allCoprime (n+1)
  simp only [Nat.succ_sub_one] at hg
  rw [← hg, quadruple_convolution]
  exact (closed_counts n).2

/-- For smaller degree m=n+1 and every larger degree, the scaled mean is
4*quadCount n - 2*coprimeCount n. The correction is the single boundary term. -/
theorem unequal_count_numerator (n : ℕ) :
    18*(4*quadCount n-2*coprimeCount n)+8 = (3*(n+1)+17)*4^(n+1) := by
  have hcomb := quadruple_convolution n
  change coprimeCount n + geometricSum 4 allCoprime (n+1) = quadCount n at hcomb
  have hsub := Nat.sub_add_cancel (show 2*coprimeCount n ≤ 4*quadCount n by omega)
  obtain ⟨hc,hq⟩ := closed_counts n
  rw [pow_succ]
  nlinarith only [hc,hq,hsub]

end CarryFactor

#print axioms CarryFactor.factor_polynomials
#print axioms CarryFactor.coprime_swap
#print axioms CarryFactor.carry_parity_polynomial
#print axioms CarryFactor.checkDivisor_sound
#print axioms CarryFactor.radix_trace
#print axioms CarryFactor.fixed_cross_sum
#print axioms CarryFactor.high_lifts
#print axioms CarryFactor.masks_in_F2
#print axioms CarryFactor.closed_counts

#print axioms CarryFactor.tag_unique
#print axioms CarryFactor.gcd_convolution
#print axioms CarryFactor.quadruple_closed_sum

#print axioms CarryFactor.integer_factor_polynomials
#print axioms CarryFactor.radix_pascal

#print axioms CarryFactor.radix_cut
#print axioms CarryFactor.radix_decode

#print axioms CarryFactor.output_exists
#print axioms CarryFactor.example_143

#print axioms CarryFactor.unequal_count_numerator
