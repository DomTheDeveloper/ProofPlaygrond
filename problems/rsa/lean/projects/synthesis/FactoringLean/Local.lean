import FactoringLean.Residues
import Mathlib.Data.Int.ModEq

namespace FactoringLean.Local

/-- The coordinate measured by the Pascal support and the product equation. -/
def F (N w x : ℤ) := 2*x^2 + (1-w)*x-N

/-- Even a guessed even count has a root to every requested binary precision. -/
theorem guessed_root (N w : ℤ) (hw : Even w) (s : ℕ) :
    (2:ℤ)^s ∣ F N w (Row.decode N w s) := by
  induction s with
  | zero => simp
  | succ j ih =>
    let x := Row.decode N w j
    let y := N+(w-2*x)*x
    have hxy : x-y=F N w x := by dsimp [F,y]; ring
    obtain ⟨v,hv⟩ := hw
    obtain ⟨u,hu⟩ := ih
    change F N w x = (2:ℤ)^j*u at hu
    have hy : (2:ℤ)^(j+1) ∣ F N w y := by
      refine ⟨u*(v-x-y),?_⟩
      calc F N w y = (x-y)*(w-2*(x+y)) := by dsimp [F,y]; ring
           _ = _ := by rw [hxy,hu,hv,pow_succ]; ring
    have he : y % (2:ℤ)^(j+1) ≡ y [ZMOD (2:ℤ)^(j+1)] := Int.emod_emod ..
    have hF : F N w (y % (2:ℤ)^(j+1)) ≡ F N w y [ZMOD (2:ℤ)^(j+1)] :=
      (((he.pow 2).mul_left 2).add (he.mul_left (1-w))).sub_right N
    change (2:ℤ)^(j+1) ∣ F N w (y % (2:ℤ)^(j+1))
    exact (Int.modEq_zero_iff_dvd.mp (hF.trans (Int.modEq_zero_iff_dvd.mpr hy)))

theorem local_pair (N w : ℤ) (hw : Even w) (s : ℕ) :
    let p := Row.decode N w s
    let q := 2*p+1-w
    p*q ≡ N [ZMOD (2:ℤ)^s] ∧ 2*p-q+1=w := by
  dsimp only
  constructor
  · apply Int.modEq_iff_dvd.mpr
    have h := guessed_root N w hw s
    convert dvd_neg.mpr h using 1 <;> unfold F <;> ring
  · ring

/-- A square-discriminant sieve over powers of two accepts every even count. -/
theorem dyadic_square (N w : ℤ) (hw : Even w) (s : ℕ) :
    ∃ y : ℤ, y^2 ≡ (w-1)^2+8*N [ZMOD (2:ℤ)^(s+3)] := by
  let p := Row.decode N w s
  obtain ⟨b,hb⟩ := guessed_root N w hw s
  change F N w p=(2:ℤ)^s*b at hb
  refine ⟨4*p+1-w,Int.modEq_iff_dvd.mpr ⟨-b,?_⟩⟩
  calc (w-1)^2+8*N-(4*p+1-w)^2 = -8*F N w p := by unfold F; ring
       _ = _ := by rw [hb,pow_add]; ring

end FactoringLean.Local
