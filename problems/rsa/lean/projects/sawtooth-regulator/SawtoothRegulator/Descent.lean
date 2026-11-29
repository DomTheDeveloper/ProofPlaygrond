module

public import SawtoothRegulator.Curves
public import SawtoothRegulator.Weights
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace SawtoothRegulator

def normForm (r s c x y : ℤ) : ℤ := r*x^2+2*s*x*y+c*y^2

theorem descent_norm {r s c d : ℤ} (root : s^2-d=r*c) (x y : ℤ) :
    (r*x+s*y)^2-d*y^2=r*normForm r s c x y := by
  unfold normForm; linear_combination y^2*root

theorem descent_discriminant {r s c d : ℤ} (root : s^2-d=r*c) :
    (2*s)^2-4*r*c=4*d := by nlinarith

theorem ramified_derivative {A B C t N : ℤ} (sqfree : Squarefree N)
    (root : N∣quad A B C t) (disc : N∣B^2-4*A*C) : N∣2*A*t+B := by
  apply (sqfree.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp
  have h := tangent_discriminant A B C t
  rw [show (2*A*t+B)^2=(B^2-4*A*C)+(4*A)*quad A B C t by linarith]
  exact dvd_add disc (dvd_mul_of_dvd_right root _)

/-- Multiplication of the two coefficients of x+y√d. -/
def quadMul (d : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1+d*a.2*b.2,a.1*b.2+a.2*b.1)
def normPair (d : ℤ) (a : ℤ × ℤ) : ℤ := a.1^2-d*a.2^2

theorem norm_multiplicative (d : ℤ) (a b : ℤ × ℤ) :
    normPair d (quadMul d a b)=normPair d a*normPair d b := by
  unfold normPair quadMul; ring

/-- Horner evaluation at t+√d, with constant-first coefficients. -/
def project (d t : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a::cs => let w := project d t cs; (a+t*w.1+d*w.2,w.1+t*w.2)

def polyAndDeriv (t : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a::cs => let w := polyAndDeriv t cs; (a+t*w.1,w.1+t*w.2)

theorem projection_derivative (d t : ℤ) (cs : List ℤ) :
    d∣(project d t cs).1-(polyAndDeriv t cs).1 ∧
    d∣(project d t cs).2-(polyAndDeriv t cs).2 := by
  induction cs with
  | nil => simp [project,polyAndDeriv]
  | cons a cs ih =>
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ih
    simp only [project,polyAndDeriv]
    exact ⟨⟨t*i+(project d t cs).2,by linear_combination t*hi⟩,
      ⟨i+t*j,by linear_combination hi+t*hj⟩⟩

theorem killed_quadratic (d : ℤ) : quadMul d (0,1) (0,1)=(d,0) := by simp [quadMul]

theorem projected_division {d a b c : ℤ} (h : a=d*c) :
    quadMul d (0,1) (b,c)=(a,b) := by simp [quadMul,h]

theorem combine_rows {N z₁ z₂ a₁ a₂ c₁ c₂ : ℤ}
    (h₁ : z₁^2 ≡ a₁*c₁ [ZMOD N]) (h₂ : z₂^2 ≡ a₂*c₂ [ZMOD N]) :
    (z₁*z₂)^2 ≡ (a₁*a₂)*(c₁*c₂) [ZMOD N] := by
  rw [mul_pow]; convert h₁.mul h₂ using 1 <;> ring

theorem private_odd_exponent (e count rest : ℕ) (he : e%2=1) (hr : rest%2=0)
    (square : (e*count+rest)%2=0) : count%2=0 := by
  simpa [Nat.add_mod,Nat.mul_mod,he,hr] using square

theorem repeated_class {R : Type*} [CommRing R] (a c : R) : (a*c)*(a*c)=(a*c)^2 := by ring

theorem common_root {N a b : ℤ} (h : a^2 ≡ b^2 [ZMOD N]) :
    N ∣ (a-b)*(a+b) := by
  have hd := Int.modEq_iff_dvd.mp h.symm
  convert hd using 1; ring

theorem two_forms (a b x y u v : ℤ) :
    (a*v*x-b*u*y)^2=(a*v^2+b*u^2)*(a*x^2+b*y^2)-a*b*(u*x+v*y)^2 := by ring

theorem indefinite_form {N x y u v : ℤ} (point : x^2-3*y^2= -N) :
    (v*x-3*u*y)^2=3*(v*y-u*x)^2-(v^2-3*u^2)*N := by
  linear_combination (v^2-3*u^2)*point

theorem two_points {x₁ y₁ x₂ y₂ : ℤ} (a b : ℤ) :
    (a*x₁^2+b*y₁^2)*(y₂^2)-(a*x₂^2+b*y₂^2)*(y₁^2) =
      a*(x₁*y₂-x₂*y₁)*(x₁*y₂+x₂*y₁) := by ring

theorem form_example : (4:ℤ)^2-3*17^2= -851 ∧ (11:ℤ)^2-3*18^2= -851 ∧
    Nat.gcd 851 (Int.natAbs (4*18-11*17))=23 := by decide

end SawtoothRegulator
