import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CarryRecurrence
/-- Low word u,v and next-word digits a,b with uv=N+M e. The next block is affine. -/
theorem seam_iff (M u v a b N e : ℤ) (hM : M≠0) (low : u*v-N=M*e) :
    M^2 ∣ (u+M*a)*(v+M*b)-N ↔ M ∣ e+v*a+u*b := by
  have identity : (u+M*a)*(v+M*b)-N = M*(e+v*a+u*b+M*a*b) := by
    linear_combination low
  rw [identity,pow_two]
  constructor
  · rintro ⟨k,h⟩
    have h' : e+v*a+u*b+M*a*b=M*k := mul_left_cancel₀ hM (by linear_combination h)
    exact ⟨k-a*b,by linear_combination h'⟩
  · rintro ⟨k,h⟩
    exact ⟨k+a*b,by linear_combination M*h⟩

/-- For low multiplicand bits 1,1,0,... the raw next column is prev+bit. -/
def triple (prev carry : ℕ) : List ℕ → List ℕ
  | [] => []
  | b::bs =>
    let c := (prev+b+carry)/2
    c::triple b c bs

theorem zero_tail (r : ℕ) (w : List ℕ) :
    triple 0 0 (List.replicate r 0 ++ w) = List.replicate r 0 ++ triple 0 0 w := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,triple,ih]

def pattern (r : ℕ) : List ℕ := [1,1,0,0] ++ List.replicate r 0
def output (r : ℕ) : List ℕ := [0,1,1,0] ++ List.replicate r 0

theorem one_pulse (r : ℕ) (w : List ℕ) :
    triple 0 0 (pattern r ++ w) = output r ++ triple 0 0 w := by
  simp [pattern,output,triple,zero_tail]

def repeatWord (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => w ++ repeatWord w k

theorem many_pulses (r k : ℕ) :
    triple 0 0 (repeatWord (pattern r) k) = repeatWord (output r) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatWord,one_pulse,ih]

end CarryRecurrence
