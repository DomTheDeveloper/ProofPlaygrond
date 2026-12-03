import AntiprimeProbability
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Batched traces for the bounded-order part of the quadratic norm-one probe. -/
namespace Antiprime.TraceSieve

/-- The split torus uses one coordinate in the base field; the nonsplit torus
uses units of the quadratic field extension. Both have this trace. -/
def tr {K : Type*} [Field K] (a : Kˣ) : K := (a : K) + ↑a⁻¹

theorem trace_eq_iff {K : Type*} [Field K] (a b : Kˣ) :
    tr a = tr b ↔ a = b ∨ a*b = 1 := by
  have id : (tr a - tr b) * ((a : K) * (b : K)) =
      ((a : K) - b) * ((a : K) * b - 1) := by
    simp only [tr, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [← sub_eq_zero]
  constructor
  · intro h
    rw [h, zero_mul] at id
    rcases mul_eq_zero.mp id.symm with h₁ | h₂
    · exact Or.inl (Units.ext (sub_eq_zero.mp h₁))
    · exact Or.inr (Units.ext (sub_eq_zero.mp h₂))
  · rintro (h | h)
    · simp [h]
    · have hh : (a : K)*b = 1 := congrArg Units.val h
      rw [hh,sub_self,mul_zero] at id
      exact (mul_eq_zero.mp id).resolve_right one_ne_zero

theorem trace_two_iff {K : Type*} [Field K] (a : Kˣ) : tr a = 2 ↔ a = 1 := by
  simpa [tr, one_add_one_eq_two] using trace_eq_iff a 1

theorem trace_pow_collision {K : Type*} [Field K] (x : Kˣ) {A B : ℕ} (h : B ≤ A) :
    tr (x^A) = tr (x^B) ↔ orderOf x ∣ A-B ∨ orderOf x ∣ A+B := by
  rw [trace_eq_iff,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,pow_add]
  have diff : x^A = x^(A-B)*x^B := by rw [← pow_add,Nat.sub_add_cancel h]
  have equiv : x^A = x^B ↔ x^(A-B) = 1 := by
    conv_lhs => rw [diff]
    exact mul_eq_right
  rw [equiv]

/-- Each positive d up to m squared appears as a giant index minus a baby index. -/
theorem grid_covers {d m : ℕ} (hd : 0<d) (hm : 0<m) (hmax : d≤m*m) :
    ∃ j i : ℕ, 0<j ∧ j≤m ∧ i<m ∧ j*m-i=d := by
  let k := d-1
  have hk : k<m*m := by dsimp [k]; omega
  have hj : k/m < m := (Nat.div_lt_iff_lt_mul hm).2 hk
  have hi := Nat.mod_lt k hm
  have hrec := Nat.mod_add_div k m
  rw [Nat.mul_comm m (k/m)] at hrec
  refine ⟨k/m+1,m-1-k%m,Nat.succ_pos _,hj,by omega,?_⟩
  rw [Nat.add_mul,one_mul]
  dsimp [k] at *
  omega

def traceBlock {K : Type*} [Field K] (x : Kˣ) (j m : ℕ) : K :=
  ∏ i ∈ Finset.range m, (tr (x^(j*m)) - tr (x^i))

theorem block_zero_iff {K : Type*} [Field K] (x : Kˣ) (j m : ℕ) :
    traceBlock x j m = 0 ↔ ∃ i<m, tr (x^(j*m)) = tr (x^i) := by
  simp [traceBlock, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem some_zero_block {K : Type*} [Field K] (x : Kˣ) {m : ℕ} (hm : 0<m)
    (hx : 0<orderOf x) (hsmall : orderOf x ≤ m*m) :
    ∃ j, 0<j ∧ j≤m ∧ traceBlock x j m = 0 := by
  obtain ⟨j,i,hj,hjm,him,hgrid⟩ := grid_covers hx hm hsmall
  have hi : i ≤ j*m := by have := Nat.le_mul_of_pos_left m hj; omega
  refine ⟨j,hj,hjm,(block_zero_iff x j m).2 ⟨i,him,(trace_pow_collision x hi).2 (Or.inl ?_)⟩⟩
  rw [hgrid]

/-- Factoring any positive T known to kill either component suffices.
Taking the two components' orders coprime prevents simultaneous first deaths
along the successive prime factors of T. Only T, not the hidden orders, is
factored in this operation. -/
theorem resolve_multiple {u v T : ℕ} (hc : u.Coprime v)
    (live : ¬(u ∣ 1 ∧ v ∣ 1)) (hT : 0<T) (hh : u ∣ T ∨ v ∣ T) :
    ∃ k ∈ Stage.checkpoints 1 T.primeFactorsList,
      Stage.separates (u ∣ k) (v ∣ k) := by
  apply (Stage.checkpoints_separate_iff hc 1 T.primeFactorsList ?_).2
  · simpa [Nat.prod_primeFactorsList hT.ne'] using And.intro hh live
  · intro z hz
    exact ⟨z,1,Nat.prime_of_mem_primeFactorsList hz,(pow_one _).symm⟩

/-- From either local collision, at least one of the two positive exponents
is a multiple of a local order; factoring this bounded integer resolves even
a trace equality on both local fields. -/
theorem resolve_leaf {K F : Type*} [Field K] [Field F] (x : Kˣ) (y : Fˣ)
    {A B : ℕ} (hAB : B<A) (hc : (orderOf x).Coprime (orderOf y))
    (live : ¬(x=1 ∧ y=1))
    (hit : tr (x^A) = tr (x^B) ∨ tr (y^A) = tr (y^B)) :
    ∃ T, (T=A-B ∨ T=A+B) ∧ 0<T ∧
      ∃ k ∈ Stage.checkpoints 1 T.primeFactorsList,
        Stage.separates (x^k=1) (y^k=1) := by
  have starts : ¬(orderOf x ∣ 1 ∧ orderOf y ∣ 1) := by
    simpa only [orderOf_dvd_iff_pow_eq_one,pow_one] using live
  have get (T : ℕ) (pos : 0<T) (h : orderOf x ∣ T ∨ orderOf y ∣ T) :
      ∃ k ∈ Stage.checkpoints 1 T.primeFactorsList,
        Stage.separates (x^k=1) (y^k=1) := by
    simpa only [orderOf_dvd_iff_pow_eq_one] using resolve_multiple hc starts pos h
  rw [trace_pow_collision x hAB.le,trace_pow_collision y hAB.le] at hit
  rcases hit with (h | h) | (h | h)
  · exact ⟨A-B,Or.inl rfl,by omega,get _ (by omega) (.inl h)⟩
  · exact ⟨A+B,Or.inr rfl,by omega,get _ (by omega) (.inl h)⟩
  · exact ⟨A-B,Or.inl rfl,by omega,get _ (by omega) (.inr h)⟩
  · exact ⟨A+B,Or.inr rfl,by omega,get _ (by omega) (.inr h)⟩

/-- A bounded residual order guarantees some nonunit trace block. Every such
block contains a resolvable leaf, and the integers factored have size at most
m²+m. The rows are independently batch-evaluable over the residue ring. -/
theorem batch_recovery {K F : Type*} [Field K] [Field F] (x : Kˣ) (y : Fˣ)
    {m : ℕ} (hm : 0<m) (hx : 0<orderOf x) (hy : 0<orderOf y)
    (small : orderOf x ≤ m*m ∨ orderOf y ≤ m*m)
    (hc : (orderOf x).Coprime (orderOf y)) (live : ¬(x=1 ∧ y=1)) :
    (∃ j, 0<j ∧ j≤m ∧ (traceBlock x j m=0 ∨ traceBlock y j m=0)) ∧
    (∀ j, 0<j → j≤m → (traceBlock x j m=0 ∨ traceBlock y j m=0) →
      ∃ i<m, ∃ T, (T=j*m-i ∨ T=j*m+i) ∧ 0<T ∧ T≤m*m+m ∧
        ∃ k ∈ Stage.checkpoints 1 T.primeFactorsList, Stage.separates (x^k=1) (y^k=1)) := by
  constructor
  · rcases small with h | h
    · obtain ⟨j,hj,hjm,hx⟩ := some_zero_block x hm hx h
      exact ⟨j,hj,hjm,Or.inl hx⟩
    · obtain ⟨j,hj,hjm,hy⟩ := some_zero_block y hm hy h
      exact ⟨j,hj,hjm,Or.inr hy⟩
  · intro j hj hjm hit
    have leaf : ∃ i<m, tr (x^(j*m))=tr (x^i) ∨ tr (y^(j*m))=tr (y^i) := by
      rcases hit with h | h
      · obtain ⟨i,hi,v⟩ := (block_zero_iff x j m).1 h
        exact ⟨i,hi,Or.inl v⟩
      · obtain ⟨i,hi,v⟩ := (block_zero_iff y j m).1 h
        exact ⟨i,hi,Or.inr v⟩
    obtain ⟨i,hi,V⟩ := leaf
    have mlo := Nat.le_mul_of_pos_left m hj
    obtain ⟨T,hT,pos,k,hk,win⟩ := resolve_leaf x y (by omega) hc live V
    refine ⟨i,hi,T,hT,pos,?_,k,hk,win⟩
    have jm := Nat.mul_le_mul_right m hjm
    rcases hT with h | h <;> omega

end Antiprime.TraceSieve
