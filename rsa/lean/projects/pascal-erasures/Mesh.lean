module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public section
open Polynomial Finset
namespace PascalErasure

def mesh (d : ℕ) (r x : ℤ) := ∏ j ∈ range d, (x-r-8*(j:ℤ))

theorem meshValue (z d : ℕ) (r : ℤ) :
    mesh d r (r+8*(z:ℤ)) = (8:ℤ)^d * (z.descFactorial d:ℤ) := by
  induction d with
  | zero => simp [mesh]
  | succ d ih =>
    simp only [mesh, prod_range_succ] at ih ⊢
    rw [ih,Nat.descFactorial_succ,pow_succ]
    by_cases h : d≤z
    · push_cast [Nat.cast_sub h]
      ring
    · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (show z<d by omega)
      simp [hz]

theorem meshAchieves (z d : ℕ) (r : ℤ) :
    (8:ℤ)^d * d.factorial ∣ mesh d r (r+8*(z:ℤ)) := by
  rw [meshValue,Nat.descFactorial_eq_factorial_mul_choose]
  refine ⟨z.choose d,?_⟩
  push_cast
  ring

theorem meshEquality (d : ℕ) (r : ℤ) :
    mesh d r (r+8*(d:ℤ)) = (8:ℤ)^d*d.factorial := by
  simp [meshValue,Nat.descFactorial_eq_factorial_mul_choose]

private theorem iterDvd (M : ℤ) (f : ℤ → ℤ) (h : ∀ x, 0≤x → M∣f x) (j : ℕ) :
    ∀ x : ℤ, 0≤x → M∣(fwdDiff (1:ℤ))^[j] f x := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply',fwdDiff]
    exact dvd_sub (ih (x+1) (by omega)) (ih x hx)

theorem monicMeshBound (P : ℤ[X]) (mon : P.Monic) (positive : 0<P.natDegree)
    (r c M : ℤ) (hyp : ∀ z : ℤ, 0≤z → M∣P.eval (r+8*z)-c) :
    M ∣ (8:ℤ)^P.natDegree * P.natDegree.factorial := by
  let lin : ℤ[X] := C 8 * X + C r
  let Q := P.comp lin
  have degLin : lin.natDegree=1 := Polynomial.natDegree_linear (by decide : (8:ℤ)≠0)
  have leadLin : lin.leadingCoeff=8 := Polynomial.leadingCoeff_linear (by decide : (8:ℤ)≠0)
  have degree : Q.natDegree=P.natDegree := by simp [Q, Polynomial.natDegree_comp,degLin]
  have lead : Q.leadingCoeff=(8:ℤ)^P.natDegree := by
    simp [Q,Polynomial.leadingCoeff_comp (show lin.natDegree≠0 by omega),mon.leadingCoeff,leadLin]
  have value (x : ℤ) : Q.eval x=P.eval (r+8*x) := by simp [Q,lin,Polynomial.eval_comp,add_comm]
  have first (x : ℤ) (hx : 0≤x) : M ∣ fwdDiff (1:ℤ) Q.eval x := by
    have h₁ := hyp (x+1) (by omega)
    have h₂ := hyp x hx
    simp only [fwdDiff,value]
    convert dvd_sub h₁ h₂ using 1 <;> ring
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have out := iterDvd M (fwdDiff (1:ℤ) Q.eval) first j 0 (by decide)
  have eq := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial Q) (0:ℤ)
  rw [degree,hj,Function.iterate_succ_apply] at eq
  rw [eq] at out
  simpa [lead,hj,smul_eq_mul] using out

#print axioms meshAchieves
#print axioms meshEquality
#print axioms monicMeshBound
end PascalErasure
