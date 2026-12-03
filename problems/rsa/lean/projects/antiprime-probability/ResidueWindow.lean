import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Recover an exact factor from a certified residue in a window of width below the modulus. -/
namespace Antiprime.ResidueWindow

/-- The first integer at or above lo having residue r modulo M, for M positive. -/
def candidate (lo r M : ℤ) : ℤ := lo + (r-lo)%M

theorem decode {lo hi r M q : ℤ} (hlo : lo≤q) (hhi : q≤hi) (hw : hi-lo<M)
    (hr : q ≡ r [ZMOD M]) : candidate lo r M = q := by
  have h := hr.sub_right lo
  change (q-lo)%M = (r-lo)%M at h
  have small : (q-lo)%M=q-lo := Int.emod_eq_of_lt (by omega) (by omega)
  unfold candidate
  rw [←h,small]
  omega

theorem unique {lo hi r M q₁ q₂ : ℤ} (h1 : lo≤q₁ ∧ q₁≤hi)
    (h2 : lo≤q₂ ∧ q₂≤hi) (hw : hi-lo<M) (hr1 : q₁ ≡ r [ZMOD M])
    (hr2 : q₂ ≡ r [ZMOD M]) : q₁=q₂ :=
  (decode h1.1 h1.2 hw hr1).symm.trans (decode h2.1 h2.2 hw hr2)

/-- Verify the decoded integer by exact division. The natural-number interface
places the decoded factor first; its cofactor is the second component. -/
def recover (n lo hi r M : ℕ) : Option (ℕ × ℕ) :=
  let d := (candidate lo r M).toNat
  if lo≤d ∧ d≤hi ∧ 1<d ∧ d<n ∧ d∣n then some (d,n/d) else none

theorem recover_sound {n lo hi r M d t : ℕ} (hit : recover n lo hi r M = some (d,t)) :
    lo≤d ∧ d≤hi ∧ 1<d ∧ 1<t ∧ d*t=n := by
  unfold recover at hit
  dsimp only at hit
  split at hit
  next h =>
    obtain ⟨hl,hh,hd,hn,hdiv⟩ := h
    cases hit
    have eqn := Nat.div_mul_cancel hdiv
    have eqn' := (Nat.mul_comm ..).trans eqn
    refine ⟨hl,hh,hd,?_,eqn'⟩
    by_contra! hsmall
    have le := Nat.mul_le_mul_left (candidate lo r M).toNat hsmall
    simp [eqn',Nat.not_le_of_lt hn] at le
  next => contradiction

theorem recover_factor {q p lo hi r M : ℕ} (hq : 1<q) (hp : 1<p)
    (hlo : lo≤q) (hhi : q≤hi) (hw : hi-lo<M) (hr : (q:ℤ) ≡ (r:ℤ) [ZMOD (M:ℤ)]) :
    recover (q*p) lo hi r M = some (q,p) := by
  have exactq : candidate (lo:ℤ) (r:ℤ) (M:ℤ) = q :=
    decode (lo := (lo:ℤ)) (hi := (hi:ℤ)) (q := (q:ℤ)) (M := (M:ℤ)) (r := (r:ℤ))
      (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by omega) hr
  have qp : q<q*p := by simpa using Nat.mul_lt_mul_of_pos_left hp (by omega : 0<q)
  have hdiv : q ∣ q*p := dvd_mul_right ..
  simp [recover,exactq,hlo,hhi,hq,qp,hdiv,Nat.mul_div_cancel_left _ (by omega : 0<q)]

end Antiprime.ResidueWindow
