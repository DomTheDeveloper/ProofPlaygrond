module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

/-! Weight bounds in the binary residue code, extraction of a one-block
minimum and the numerical three-regime formula. -/
@[expose] public section

namespace LatticeSupport.RankOne
open Polynomial
abbrev BinPoly := Polynomial (ZMod 2)

theorem frobenius_half (n : ℕ) :
    ((X : BinPoly) + 1)^(2^n) = X^(2^n) + 1 := by
  simpa using (add_pow_char_pow (X : BinPoly) 1 2 n)

theorem weight_at_least_two (f : BinPoly) (hf : f ≠ 0)
    (divides : X+1 ∣ f) : 2 ≤ f.support.card := by
  obtain ⟨g,hg⟩ := divides
  have hz : f.eval 1 = 0 := by
    rw [hg,eval_mul,eval_add,eval_X,eval_one]
    rw [show (1+1 : ZMod 2) = 0 by decide, zero_mul]
  have hc : f.support.card ≠ 0 := by simpa using hf
  by_contra! h
  obtain ⟨n,c,hn,hf'⟩ := Polynomial.card_support_eq_one.mp (by omega : f.support.card = 1)
  simp [hf'] at hz
  exact hn hz

/-- A multiple of X^m+1 with quotient degree below m consists of two copies.
The intervals of exponents are disjoint. -/
theorem duplicate_support (g : BinPoly) {m : ℕ} (hm : g.natDegree < m) :
    ((X^m + 1)*g).support.card = 2*g.support.card := by
  let e : ℕ ↪ ℕ := ⟨fun k => k+m, fun _ _ h => Nat.add_right_cancel h⟩
  have eqs : ((X^m+1)*g).support = g.support ∪ g.support.map e := by
    ext k
    simp only [Finset.mem_union, Finset.mem_map, mem_support_iff, add_mul, one_mul,
      coeff_add, coeff_X_pow_mul']
    by_cases hk : m ≤ k
    · have zero := coeff_eq_zero_of_natDegree_lt (hm.trans_le hk)
      simp only [ite_eq_left hk, zero, add_zero, ne_eq, not_true_eq_false, false_or]
      constructor
      · intro h
        exact ⟨k-m,h, Nat.sub_add_cancel hk⟩
      · rintro ⟨n,hn,he⟩
        change n+m = k at he
        simpa [← he] using hn
    · simp only [ite_eq_right hk, zero_add]
      constructor
      · exact Or.inl
      · rintro (h | ⟨n,_,he⟩)
        · exact h
        · change n+m = k at he
          omega
  have disj : Disjoint g.support (g.support.map e) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨n,_,he⟩ := Finset.mem_map.mp hj'
    change n+m = j at he
    have := le_natDegree_of_mem_supp j hj
    omega
  rw [eqs,Finset.card_union_of_disjoint disj,Finset.card_map]
  omega

theorem high_weight (g : BinPoly) {m : ℕ} (hm : g.natDegree < m)
    (hg : g ≠ 0) (divides : X+1 ∣ g) : 4 ≤ ((X^m+1)*g).support.card := by
  rw [duplicate_support g hm]
  have := weight_at_least_two g hg divides
  omega

/-- High multiplicity forces at least four nonzero binary coefficients. -/
theorem high_code_weight (f : BinPoly) (n j : ℕ) (hi : 2^n < j)
    (deg : f.natDegree < 2 * 2^n) (nonzero : f ≠ 0)
    (divides : (X+1)^j ∣ f) : 4 ≤ f.support.card := by
  obtain ⟨q,hq⟩ := divides
  let m := 2^n
  let g : BinPoly := (X+1)^(j-m)*q
  have hm : m < j := hi
  have form : f = (X^m+1)*g := by
    calc
      f = (X+1)^(m+(j-m))*q := by simpa [Nat.add_sub_of_le hm.le] using hq
      _ = (X^m+1)*g := by rw [pow_add, ← mul_assoc (X^m+1), ← frobenius_half n]
  have hg : g ≠ 0 := by rintro eq; simp [form,eq] at nonzero
  have dm : ((X : BinPoly)^m+1).natDegree = m := by
    simpa only [map_one] using (natDegree_X_pow_add_C (R := ZMod 2) (n := m) (r := 1))
  have nonzeroFac : ((X : BinPoly)^m+1) ≠ 0 := by
    rintro eq; simp [form,eq] at nonzero
  rw [form, natDegree_mul nonzeroFac hg,dm] at deg
  have dg : g.natDegree < m := by change m+g.natDegree < 2*m at deg; omega
  have factor : X+1 ∣ g := by
    use (X+1)^(j-m-1)*q
    dsimp [g]
    rw [← mul_assoc, ← pow_succ', show j-m-1+1 = j-m by omega]
  rw [form]
  exact high_weight g dg hg factor

/-- With a quarter-turn available in the base field, the isolated-block
minimum beats every candidate occupying two or more blocks. -/
theorem contraction_exact {X : Type*} (valid : X → Prop) (blocks : X → ℕ)
    (cost : X → ℚ) (m c : ℚ) (base : c ≤ 2*m) (hm : 0 ≤ m)
    (single : ∀ x, valid x → blocks x ≤ 1 → c ≤ cost x)
    (energy : ∀ x, valid x → (blocks x : ℚ)*m ≤ cost x) :
    ∀ x, valid x → c ≤ cost x := by
  intro x hx
  by_cases h : blocks x ≤ 1
  · exact single x hx h
  · have k : 2 ≤ blocks x := by omega
    exact base.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast k) hm).trans (energy x hx))

/-- In the middle valuation regime both upper bounds are attained by
candidates, and the binary residue dichotomy supplies the matching lower bound. -/
theorem middle_minimum {m c opt : ℚ} (isolated : opt ≤ c) (double : opt ≤ 2*m)
    (lower : c ≤ opt ∨ 2*m ≤ opt) : opt = min c (2*m) :=
  le_antisymm (le_min isolated double) (lower.elim min_le_of_left_le min_le_of_right_le)

theorem large_minimum {m c opt : ℚ} (isolated : opt ≤ c) (twice : c ≤ 4*m)
    (lower : c ≤ opt ∨ 4*m ≤ opt) : opt = c :=
  le_antisymm isolated (lower.elim id twice.trans)

end LatticeSupport.RankOne
