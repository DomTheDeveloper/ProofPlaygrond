module

public import SawtoothRegulator.Base
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

namespace SawtoothRegulator

/-- The Kronecker character for 4N at positive integer arguments, extended by zero at zero. -/
def chi (N n : ℕ) : ℤ := if n%2=0 then 0 else jacobiSym (4*(N:ℤ)) n

def moment (N a H j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range H, chi N (a+k)*(k:ℤ)^j

theorem polynomial_moments (N a H d : ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Finset.range H, chi N (a+i)*(∑ j ∈ Finset.range d, c j*(i:ℤ)^j)) =
      ∑ j ∈ Finset.range d, c j*moment N a H j := by
  simp only [moment,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; ring

theorem linear_interpolant (N a H : ℕ) (l r : ℤ) :
    (∑ k ∈ Finset.range H, chi N (a+k)*(((H:ℤ)-k)*l+k*r)) =
      ((H:ℤ)*moment N a H 0-moment N a H 1)*l+moment N a H 1*r := by
  simp only [moment, pow_zero, pow_one, mul_one, sub_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem parity_weight (v w : ℤ) (hv : v=0 ∨ v=1 ∨ v= -1) :
    w*(1-v) ≡ (if v=0 then w else 0) [ZMOD 2] := by
  rcases hv with rfl|rfl|rfl <;> simp [Int.ModEq,Int.mul_emod]

theorem weighted_missing (s : Finset ℕ) (v w : ℕ → ℤ)
    (signs : ∀ n ∈ s, v n=0 ∨ v n=1 ∨ v n= -1) :
    (∑ n ∈ s, w n*(1-v n)) ≡ (∑ n ∈ s, if v n=0 then w n else 0) [ZMOD 2] :=
  Int.ModEq.sum fun n hn => parity_weight (v n) (w n) (signs n hn)

theorem single_multiple {r n : ℕ} (hr : 0<r) (lo : 0<n) (hi : n<2*r) :
    r∣n ↔ n=r := by
  constructor
  · rintro ⟨k,rfl⟩
    have k0 : 0<k := Nat.pos_of_mul_pos_left lo
    have k1 : k<2 := by by_contra! bad; nlinarith [Nat.mul_le_mul_left r bad]
    have : k=1 := by omega
    simp [this]
  · rintro rfl; exact dvd_rfl

theorem nonunit_only_at_factor {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : q<p) (lo : q<n) (hi : n<2*q) (odd : n%2=1) :
    ¬Nat.Coprime (4*(p*q)) n ↔ n=p := by
  have two : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have four : Nat.Coprime 4 n := by simpa using two.mul_left two
  have P := single_multiple (r:=p) (n:=n) hp.pos (by omega) (by omega)
  have Q := single_multiple (r:=q) (n:=n) hq.pos (by omega) hi
  simp only [Nat.coprime_mul_iff_left, four, true_and, hp.coprime_iff_not_dvd,
    hq.coprime_iff_not_dvd, P,Q]
  omega

theorem odd_symbol_zero {N n : ℕ} (hn : n%2=1) :
    chi N n=0 ↔ ¬Nat.Coprime (4*N) n := by
  have hn0 : n ≠ 0 := by omega
  letI : NeZero n := ⟨hn0⟩
  simp only [chi, hn, Nat.reduceEqDiff, if_false]
  rw [jacobiSym.eq_zero_iff_not_coprime]
  norm_cast

theorem branch_parity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : q<p)
    (s : Finset ℕ) (range : ∀ n∈s, q<n ∧ n<2*q ∧ n%2=1) (weight : ℕ → ℤ) :
    (∑ n∈s, weight n*(1-chi (p*q) n)) ≡ (if p∈s then weight p else 0) [ZMOD 2] := by
  have signs (n : ℕ) (hn : n∈s) : chi (p*q) n=0 ∨ chi (p*q) n=1 ∨ chi (p*q) n= -1 := by
    have h := (range n hn).2.2
    simpa [chi,h] using jacobiSym.trichotomy (4*((p*q:ℕ):ℤ)) n
  have zeros (n : ℕ) (hn : n∈s) : chi (p*q) n=0 ↔ n=p := by
    obtain ⟨lo,hi,odd⟩ := range n hn
    exact (odd_symbol_zero odd).trans (nonunit_only_at_factor hp hq pq lo hi odd)
  have missing : (∑ n∈s, if chi (p*q) n=0 then weight n else 0)=
      (if p∈s then weight p else 0) := by
    calc
      _ = ∑ n∈s, if n=p then weight n else 0 := by
        apply Finset.sum_congr rfl; intro n hn; simp only [zeros n hn]
      _ = _ := by simp
  exact missing ▸ weighted_missing s _ weight signs

theorem constant_moment_branch {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : q<p)
    (s : Finset ℕ) (range : ∀ n∈s, q<n ∧ n<2*q ∧ n%2=1) :
    (s.card:ℤ) - (∑ n∈s, chi (p*q) n) ≡ (if p∈s then 1 else 0) [ZMOD 2] := by
  simpa [Finset.sum_sub_distrib] using branch_parity hp hq pq s range (fun _ => 1)

theorem binomial_digit (n k : ℕ) : n.choose (2^k) ≡ n/2^k [MOD 2] := by
  induction k generalizing n with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := two
    have luc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=n) (k:=2^k*2)
    simp only [Nat.mul_mod_left,Nat.choose_zero_right,Nat.mul_div_cancel _ (by decide : 0<2),
      one_mul] at luc
    rw [pow_succ, Nat.mul_comm (2^k) 2, ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 2 (2^k)]
    exact luc.trans (ih (n/2))

end SawtoothRegulator
