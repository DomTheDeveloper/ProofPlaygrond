module
public import HalfRow
public import Mathlib.Tactic.LinearCombination
public section

namespace PascalErasure

/-- Two equal count prefixes link the two displacements, even when product low bits are erased. -/
theorem countDirection {p q P Q C D : ℤ} (h : 2*C+q=2*p+1) (h' : 2*D+Q=2*P+1)
    (k : ℕ) (same : (2:ℤ)^k ∣ D-C) :
    (2:ℤ)^(k+1) ∣ 2*(P-p)-(Q-q) := by
  obtain ⟨z,hz⟩ := same
  refine ⟨z,?_⟩
  rw [pow_succ]
  linear_combination h - h' + 2*hz

/-- When products also agree at the target precision, both factor displacements divide into strides. -/
theorem commonResidues {p q P Q : ℤ} (oq : Odd q) (k : ℕ)
    (direction : (2:ℤ)^k ∣ 2*(P-p)-(Q-q))
    (sameProd : (2:ℤ)^k ∣ P*Q-p*q) :
    (2:ℤ)^k ∣ P-p ∧ (2:ℤ)^k ∣ Q-q := by
  obtain ⟨v,hv⟩ := oq
  have unit : IsCoprime (2:ℤ) (q+2*P) := ⟨-(v+P),1,by rw [hv]; ring⟩
  have product : (2:ℤ)^k ∣ (P-p)*(q+2*P) := by
    have t := dvd_add sameProd (dvd_mul_of_dvd_right direction P)
    convert t using 1; ring
  have one := unit.pow_left.dvd_of_dvd_mul_right product
  refine ⟨one,?_⟩
  have total := dvd_sub (dvd_mul_of_dvd_right one 2) direction
  convert total using 1; ring

/-- The direction lemma for the genuine counts of two balanced Pascal rows. -/
theorem rowDirection {p q P Q : ℕ} (p₁ : p.Prime) (q₁ : q.Prime) (o₁ : q<p)
    (b₁ : p<2*q) (e₁ : Odd (p*q)) (p₂ : P.Prime) (q₂ : Q.Prime)
    (o₂ : Q<P) (b₂ : P<2*Q) (e₂ : Odd (P*Q)) (k : ℕ)
    (same : (2:ℤ)^k ∣ (PascalInformation.halfCount (P*Q):ℤ)-PascalInformation.halfCount (p*q)) :
    (2:ℤ)^(k+1) ∣ 2*((P:ℤ)-p)-((Q:ℤ)-q) := by
  have h := PascalInformation.balanced_count p₁ q₁ o₁ b₁ e₁
  have H := PascalInformation.balanced_count p₂ q₂ o₂ b₂ e₂
  zify at h H
  exact countDirection h H k same

theorem displacementEquation (p q h a b : ℤ) :
    (p+h*a)*(q+h*b)-p*q = h*(b*p+a*q+h*a*b) := by ring

/-- A primitive direction leaves one integer parameter on each affine line, including the axes. -/
theorem sameLine {a b p q P Q : ℤ} (cop : IsCoprime a b)
    (line : b*P+a*Q = b*p+a*q) :
    ∃ t : ℤ, P-p=a*t ∧ Q-q=-(b*t) := by
  obtain ⟨u,v,hu⟩ := cop
  refine ⟨u*(P-p)-v*(Q-q),?_,?_⟩
  · linear_combination -(P-p)*hu + v*line
  · linear_combination -(Q-q)*hu + u*line

/-- An odd divisor of a product displacement 2^a z divides its signed block displacement z. -/
theorem oddStride {h z : ℤ} (odd : Odd h) (a : ℕ) (d : h ∣ (2:ℤ)^a*z) : h∣z := by
  obtain ⟨v,hv⟩ := odd
  have c : IsCoprime h (2:ℤ) := ⟨1,-v,by rw [hv]; ring⟩
  exact c.pow_right.dvd_of_dvd_mul_left d

#print axioms countDirection
#print axioms commonResidues
#print axioms rowDirection
#print axioms sameLine
#print axioms oddStride
end PascalErasure
