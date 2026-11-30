module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Ring

/-! Algebraic steps of the subfield proof. The factorization of an invariant
ideal and the Galois lift of the last coordinate are inputs to these lemmas. -/
@[expose] public section

namespace LatticeSupport

theorem ramified_sandwich {R : Type*} [CommRing R] (p B : Ideal R)
    {j d : ℕ} (hjd : j ≤ d) (ram : (2 : R) ∈ p ^ d) :
    (∀ z ∈ B, 2 * z ∈ p^j * B) ∧ p^j * B ≤ B := by
  constructor
  · intro z hz
    exact Ideal.mul_mem_mul ((Ideal.pow_le_pow_right hjd) ram) hz
  · exact Ideal.mul_le_right

/-- Clear the component in the kernel after lifting the last coordinate. -/
theorem assemble_lifts {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (M D : AddSubgroup V) (last : V →+ W) (A : ℕ) (inside : D ≤ M)
    (kernel : ∀ v ∈ M, last v = 0 → A • v ∈ D)
    (lift : ∀ v ∈ M, ∃ c ∈ D, last c = (4*A) • last v) :
    ∀ v ∈ M, (4*A^2) • v ∈ D := by
  intro v hv
  obtain ⟨c,hc,hl⟩ := lift v hv
  let w := (4*A) • v - c
  have hw : w ∈ M := M.sub_mem (M.nsmul_mem hv _) (inside hc)
  have hw0 : last w = 0 := by simp [w,hl]
  have h := D.add_mem (kernel w hw hw0) (D.nsmul_mem hc A)
  simp only [w, nsmul_sub, sub_add_cancel, smul_smul] at h
  simpa only [show A*(4*A) = 4*A^2 by ring] using h

/-- The constants in the rank induction are uniform in the field degree. -/
def rankConstant : ℕ → ℕ
  | 0 => 2  -- index zero is module rank one
  | n+1 => 4 * (rankConstant n)^2

theorem rankConstant_formula (n : ℕ) :
    4 * rankConstant n = 8^(2^n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rankConstant, pow_succ (2 : ℕ), pow_mul, ← ih]
    ring

end LatticeSupport
