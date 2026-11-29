import StepFactor

namespace StepFactor

/-- With a fixed root floor and a factor at least X, admissible cofactors
in the dyadic interval span at most four consecutive integers. -/
theorem anchor_four {X a p q₁ q₂ : Nat} (ha : a < 2*X) (hp : X ≤ p)
    (left : a*a ≤ p*q₁) (right : p*q₂ < (a+1)*(a+1)) : q₂ < q₁+4 := by
  apply Classical.byContradiction
  intro far
  have mult := Nat.mul_le_mul_left p (show q₁+4 ≤ q₂ by omega)
  have expansion : (a+1)*(a+1) = a*a+(a+a+1) := by
    simp [Nat.add_mul,Nat.mul_add] <;> omega
  rw [Nat.mul_add,Nat.mul_comm p 4] at mult
  rw [expansion] at right
  omega

#print axioms anchor_four

private theorem flatLengthBound {α β : Type} (xs : List α) (f : α → List β)
    (cap : Nat) (size : ∀ x, (f x).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := size x
    omega

/-- Summing the local four-cofactor bound over all proposed smaller divisors
and anchors gives an upper bound even if the lists contain duplicates. -/
theorem candidate_cover_bound {α β γ : Type} (as_ : List α) (ps : α → List β)
    (qs : α → β → List γ) (k : Nat) (pCap : ∀ a, (ps a).length ≤ k)
    (qCap : ∀ a p, (qs a p).length ≤ 4) :
    (as_.flatMap (fun a => (ps a).flatMap (qs a))).length ≤ as_.length*(k*4) := by
  apply flatLengthBound
  intro a
  exact Nat.le_trans (flatLengthBound (ps a) (qs a) 4 (qCap a))
    (Nat.mul_le_mul_right 4 (pCap a))

#print axioms candidate_cover_bound

/-- Total gate charge of the fixed-width Fermat circuit in boolean_steps.py,
with the public input length, a square flag and the two proven first-hit ranks. -/
def gateCharge (b : Nat) (square : Bool) (raw admitted : Nat) : Nat :=
  let w := 2*b + 4
  let root := (w/2)*9*w
  root + w + (if square then 0 else 11*w) + 8*raw +
    (root+w)*admitted + 10*w*(raw-1) + 12*w+1

def trialGateCharge (b divisors : Nat) : Nat :=
  let w := 2*b+4
  divisors*(9*w*b+w)+(divisors-1)*5*w+w+1

/-- Alternating one charged operation of each worker, with the first worker first. -/
def alternating (first second : Nat) := min (2*first-1) (2*second)

theorem alternating_bound (first second : Nat) :
    alternating first second ≤ 2*min first second := by
  unfold alternating
  omega

def semiprimePair (n cap : Nat) : Option (List Nat) :=
  (split n cap).divisor.map (fun d => [d,n/d])

theorem semiprimePair_correct {p q k : Nat} {fs : List Nat}
    (hp : CubeRootFactor.Prime p) (hq : CubeRootFactor.Prime q)
    (hit : semiprimePair (p*q) k = some fs) :
    CubeRootFactor.product fs = p*q ∧ ∀ x ∈ fs, CubeRootFactor.Prime x := by
  unfold semiprimePair at hit
  cases found : (split (p*q) k).divisor with
  | none => simp [found] at hit
  | some d =>
    simp [found] at hit
    subst fs
    exact sparse_semiprime_complete hp hq found

example : gateCharge 40 false 54 13 = 492589 := by decide
example : gateCharge 40 false 1755 439 = 15497173 := by decide

#print axioms semiprimePair_correct

end StepFactor
