import Std
namespace RSA.MiddleBits

theorem selected_le_total (selected total : List Nat)
    (lengths : selected.length = total.length)
    (pointwise : ∀ i : Nat, (selected[i]?).getD 0 ≤ (total[i]?).getD 0) :
    selected.sum ≤ total.sum := by
  induction selected generalizing total with
  | nil => simp
  | cons x xs ih =>
    cases total with
    | nil => simp at lengths
    | cons y ys =>
      have h : x ≤ y := by simpa using pointwise 0
      have hs : xs.sum ≤ ys.sum :=
        ih ys (by simpa using lengths) (fun i => by simpa using pointwise (i+1))
      exact Nat.add_le_add h hs

def num (x m h t b k : Nat) :=
  (16*(k+3)*1024*2^(h-1))^2 * (2*2^(t-1)*2^b) * (2*m*(m+2*x)+b*x^2)
def den (x m : Nat) := (x/1024)^2 * (2*m)
set_option maxRecDepth 12000 in
set_option exponentiation.threshold 5000 in
theorem central_constant :
    2^154 * num (2^1023) (2^1280) 12 10 512 768 < den (2^1023) (2^1280) := by decide
end RSA.MiddleBits
