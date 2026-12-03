import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega
import PascalPrediction.Challenge

namespace PascalPrediction.Midpoints
open PascalPrediction.Challenge

def start := root+1
def width : ℕ := 1048576

structure Wheel where
  modulus : ℕ
  depth : ℕ
  bits : ℕ

/-- Double a periodic block e times using disjoint bit ranges. -/
def repeatBlock (v m : ℕ) : ℕ → ℕ
  | 0 => v
  | e+1 =>
    let lower := repeatBlock v m e
    lower ||| (lower <<< (m*2^e))

theorem repeat_contains (v m e i : ℕ) (hi : i < m*2^e)
    (hb : v.testBit (i%m)=true) : (repeatBlock v m e).testBit i=true := by
  induction e generalizing i with
  | zero =>
    have hi' : i < m := by simpa using hi
    simpa [repeatBlock, Nat.mod_eq_of_lt hi'] using hb
  | succ e ih =>
    have hi' : i < m*2^e+m*2^e := by simpa [pow_succ, Nat.mul_assoc, Nat.mul_two, Nat.mul_add] using hi
    rw [repeatBlock, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : i < m*2^e
    · simp [ih i h hb]
    · have hle : m*2^e ≤ i := by omega
      have sum : i-m*2^e+m*2^e=i := by omega
      have hmod : (i-m*2^e)%m=i%m := by
        calc
          _ = (i-m*2^e+m*2^e)%m := by simp
          _ = _ := by rw [sum]
      have lifted := ih (i-m*2^e) (by omega) (by simpa [hmod] using hb)
      simp [hle, lifted]

def wheels : List Wheel := [
  ⟨64, 14, 36592305326653570⟩,
  ⟨3, 19, 3⟩,
  ⟨5, 18, 22⟩,
  ⟨7, 18, 71⟩,
  ⟨11, 17, 665⟩,
  ⟨13, 17, 6198⟩,
  ⟨17, 16, 110339⟩,
  ⟨19, 16, 241281⟩,
  ⟨23, 16, 2591006⟩,
  ⟨29, 16, 99409536⟩,
  ⟨31, 16, 1463468481⟩,
  ⟨37, 15, 26181627810⟩,
  ⟨41, 15, 2079744969604⟩,
  ⟨43, 15, 6609383116829⟩,
  ⟨47, 15, 66048265251683⟩,
  ⟨53, 15, 3822034670116362⟩,
  ⟨59, 15, 567279084292950662⟩,
  ⟨61, 15, 758212557133237875⟩,
  ⟨67, 14, 133064621857810542841⟩]

def valid (w : Wheel) : Bool := decide (
  0 < w.modulus ∧ width ≤ w.modulus*2^w.depth ∧
  ∀ i j : Fin w.modulus,
    (start + (i:ℕ))^2 % w.modulus = (N + (j:ℕ)^2) % w.modulus →
    w.bits.testBit (i:ℕ) = true)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000000

def intersection (ws : List Wheel) : ℕ :=
  ws.foldr (fun w acc ↦ repeatBlock w.bits w.modulus w.depth &&& acc) (2^width-1)

theorem wheels_valid : wheels.all valid=true := by decide +kernel
theorem empty_intersection : intersection wheels=0 := by decide +kernel

theorem survives (ws : List Wheel) (hws : ws.all valid=true) {i h : ℕ}
    (hi : i < width) (heq : (start+i)^2=N+h^2) :
    (intersection ws).testBit i=true := by
  induction ws with
  | nil => simpa [intersection, hi]
  | cons w ws ih =>
    have hw : valid w=true := (List.all_eq_true.mp hws) _ (by simp)
    have ht : ws.all valid=true := List.all_eq_true.mpr (fun a ha ↦
      List.all_eq_true.mp hws a (by simp [ha]))
    have hw' : 0 < w.modulus ∧ width ≤ w.modulus*2^w.depth ∧
        ∀ u v : Fin w.modulus, (start+(u:ℕ))^2%w.modulus=(N+(v:ℕ)^2)%w.modulus →
          w.bits.testBit (u:ℕ)=true := by simpa [valid] using hw
    let u : Fin w.modulus := ⟨i%w.modulus, Nat.mod_lt _ hw'.1⟩
    let v : Fin w.modulus := ⟨h%w.modulus, Nat.mod_lt _ hw'.1⟩
    have left : (start+(u:ℕ))^2 ≡ (start+i)^2 [MOD w.modulus] :=
      ((Nat.ModEq.refl start).add (Nat.mod_modEq i w.modulus)).pow 2
    have right : N+(v:ℕ)^2 ≡ N+h^2 [MOD w.modulus] :=
      (Nat.ModEq.refl N).add ((Nat.mod_modEq h w.modulus).pow 2)
    rw [heq] at left
    have hb := hw'.2.2 u v (left.trans right.symm)
    have hr := repeat_contains w.bits w.modulus w.depth i (lt_of_lt_of_le hi hw'.2.1) hb
    change (repeatBlock w.bits w.modulus w.depth &&& intersection ws).testBit i=true
    simp [hr, ih ht]

theorem no_square {i h : ℕ} (hi : i < width) : (start+i)^2 ≠ N+h^2 := by
  intro heq
  have hbit := survives wheels wheels_valid hi heq
  simpa [empty_intersection] using hbit

def firstUntestedOdd : ℕ := start+width+1
def minimumGap : ℕ := 18840890250637729685551573706582886180488396214722331099764035044708787876

theorem gap_rounding :
    start%2=0 ∧ width%2=0 ∧ minimumGap=2*(minimumGap/2) ∧
    (minimumGap/2-1)^2+N < firstUntestedOdd^2 ∧
    firstUntestedOdd^2 ≤ (minimumGap/2)^2+N ∧ 2^243 ≤ minimumGap ∧ minimumGap < 2^244 := by
  decide +kernel

theorem bound_for_midpoint {a h : ℕ} (ha : start ≤ a) (odd : a%2=1)
    (he : a^2=N+h^2) : minimumGap ≤ 2*h := by
  obtain ⟨hs, hw, hEven, hlow, _, _, _⟩ := gap_rounding
  have beyond : firstUntestedOdd ≤ a := by
    by_contra! small
    unfold firstUntestedOdd at small
    have offset : a-start < width := by omega
    have bad := no_square (i := a-start) (h := h) offset
    have recover : start+(a-start)=a := by omega
    exact bad (by rw [recover]; exact he)
  have lowerSq : firstUntestedOdd^2 ≤ a^2 := by gcongr
  by_contra! tooSmall
  have lower : h ≤ minimumGap/2-1 := by omega
  have upperSq : h^2 ≤ (minimumGap/2-1)^2 := by gcongr
  omega

#print axioms bound_for_midpoint
#print axioms no_square
#print axioms empty_intersection
end PascalPrediction.Midpoints
