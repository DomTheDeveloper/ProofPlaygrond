import Research.SquareCollisionCount
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Direct square-collision row counts at all positive moduli -/

namespace Research.SquareCollisionCount

/-- The number of choices of x for the difference d = x − y. -/
def squareRow (n d : ℕ) : ℕ :=
  let g := Nat.gcd (2*d) n
  if g ∣ d^2 then g else 0

/-- A direct, factor-free evaluator for every positive modulus. -/
def squareRowSum (n : ℕ) : ℕ := ∑ d ∈ Finset.range n, squareRow n d

private theorem linearSolvable (n a t : ℕ) [NeZero n] :
    (∃ x : ZMod n, (a : ZMod n)*x = (t : ZMod n)) ↔ Nat.gcd a n ∣ t := by
  constructor
  · rintro ⟨x,h⟩
    have hh : (a*x.val : ℕ) ≡ t [MOD n] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa)
    exact (hh.dvd_iff (Nat.gcd_dvd_right a n)).mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a n) _)
  · rintro ⟨k,rfl⟩
    have ha := (ZMod.intCast_eq_intCast_iff _ _ n).mpr (Int.gcd_a_modEq a n)
    push_cast at ha
    refine ⟨(Nat.gcdA a n : ZMod n) * (k : ZMod n), ?_⟩
    rw [← mul_assoc, ha, Nat.cast_mul]

private def translateSolution {R : Type*} [CommRing R] (a t z : R) (h : a*z=t) :
    {x : R // a*x=t} ≃ {x : R // a*x=0} where
  toFun x := ⟨x.val-z, by rw [mul_sub, x.property, h, sub_self]⟩
  invFun x := ⟨x.val+z, by rw [mul_add, x.property, h, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

/-- Number of solutions to one linear congruence over the residue ring. -/
theorem linearRowCard (n a t : ℕ) [NeZero n] :
    Fintype.card {x : ZMod n // (a : ZMod n)*x = (t : ZMod n)} =
      if Nat.gcd a n ∣ t then Nat.gcd a n else 0 := by
  split_ifs with ht
  · obtain ⟨z,hz⟩ := (linearSolvable n a t).mpr ht
    let f : ZMod n →+ ZMod n := nsmulAddMonoidHom a
    have e : {b : ZMod n // (a : ZMod n)*b=0} ≃ f.ker := Equiv.subtypeEquivProp (by
      funext b
      apply propext
      simp [f, AddMonoidHom.mem_ker, nsmul_eq_mul])
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ((translateSolution _ _ z hz).trans e),
      IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => ht ((linearSolvable n a t).mp ⟨x.val,x.property⟩)⟩

private def differenceRowEquiv (R : Type*) [CommRing R] :
    Collision R ≃ {z : R × R // (2*z.1)*z.2=z.1^2} where
  toFun x := ⟨(x.val.1-x.val.2,x.val.1), by
    change 2*(x.val.1-x.val.2)*x.val.1=(x.val.1-x.val.2)^2
    linear_combination x.property⟩
  invFun z := ⟨(z.val.2,z.val.2-z.val.1), by
    change z.val.2^2 = (z.val.2-z.val.1)^2
    linear_combination z.property⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl (sub_sub_cancel _ _)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext (sub_sub_cancel _ _) rfl

/-- The direct row sum counts ordered square collisions, including at even moduli. -/
theorem count_eq_squareRowSum (n : ℕ) [NeZero n] : count n = squareRowSum n := by
  have h (d : ZMod n) :
      Fintype.card {x : ZMod n // (2*d)*x=d^2} = squareRow n d.val := by
    refine (Fintype.card_congr (Equiv.subtypeEquivProp ?_)).trans (linearRowCard n (2*d.val) (d.val^2))
    funext x
    apply propext
    simp
  calc
    count n = Fintype.card ((d : ZMod n) × {x : ZMod n // (2*d)*x=d^2}) :=
      Fintype.card_congr ((differenceRowEquiv (ZMod n)).trans
        (Equiv.subtypeProdEquivSigmaSubtype (fun (d x : ZMod n) => (2*d)*x=d^2)))
    _ = ∑ d : ZMod n, squareRow n d.val := by simp_rw [Fintype.card_sigma, h]
    _ = squareRowSum n := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ k => exact Fin.sum_univ_eq_sum_range (squareRow (k+1)) (k+1)

end Research.SquareCollisionCount
