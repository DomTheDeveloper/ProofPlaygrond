import Init

namespace BranchArchive

/-- No single integer cutoff, in either orientation, labels four increasing
    observations left, right, left, right. A true value denotes right. -/
theorem threeReversals {a b c d : Nat} (hab : a < b) (hbc : b < c) (_hcd : c < d) :
    ¬ ∃ k : Nat, (a < k ∧ k ≤ b ∧ c < k ∧ k ≤ d) ∨
                  (k ≤ a ∧ b < k ∧ k ≤ c ∧ d < k) := by
  rintro ⟨k, h | h⟩ <;> omega

/-- Open research question. The success counts must come from the same
    independently withheld eligible population at each width. A positive
    inverse-polynomial gain must persist for every sufficiently large width. -/
def PersistentBranchGain (cases baseline candidate : Nat → Nat) : Prop :=
  ∃ k start : Nat, ∀ w ≥ start, 0 < cases w ∧
    baseline w ≤ cases w ∧ candidate w ≤ cases w ∧
    cases w + (w+1)^k * baseline w ≤ (w+1)^k * candidate w

/-- Open decision question. A numerical midpoint oracle must be correct on
    every input in its declared population. The charge must count bit operations
    for the same run, including preprocessing. -/
def EfficientExactDirection (eligible : Nat → Nat → Nat → Prop)
    (run : Nat → Nat → Bool × Nat) : Prop :=
  ∃ C k : Nat, 0 < C ∧ ∀ p q m, eligible p q m →
    (run (p*q) m).1 = decide (m ≤ q) ∧
    (run (p*q) m).2 ≤ C * (Nat.log2 (p*q) + Nat.log2 (m+1) + 2)^k

/-- Within one tooth the increase between two columns is a multiple of its row prime. -/
theorem rowStep (q a b : Nat) : q * (a+b) = q*a + q*b := Nat.mul_add ..

/-- Two full-depth numerical bisections on [8,16) take three turns.
    The larger primes in 7×11 and 7×13 both violate the proposed divisibility. -/
theorem turnCountCounterexamples : ¬ 11 ∣ 3 ∧ ¬ 13 ∣ 3 := by decide

/-- Fold a list of numerical bisection directions onto its starting prefix. -/
def follow (start : Nat) (turns : List Bool) : Nat :=
  turns.foldl (fun n b => 2*n + b.toNat) start

theorem splitTranscript (n : Nat) (xs ys : List Bool) :
    follow n (xs ++ ys) = follow (follow n xs) ys := by
  simp [follow, List.foldl_append]

theorem labelledPaths :
    follow 1 [false,true,true] = 11 ∧ follow 1 [true,false,true] = 13 := by decide

/-- Generate the labelled low-order turns in their search order, most significant first.
    This definition uses q itself, just as a labelled transcript does. -/
def labelledTurns (q : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => labelledTurns (q/2) k ++ [decide (q%2 = 1)]

theorem labelledLength (q k : Nat) : (labelledTurns q k).length = k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp [labelledTurns, ih]

/-- Starting with the high prefix, the transcript reconstructs the complete integer. -/
theorem readLabelledTurns (q k : Nat) :
    follow (q / 2^k) (labelledTurns q k) = q := by
  induction k generalizing q with
  | zero => simp [labelledTurns, follow]
  | succ k ih =>
    rw [labelledTurns, splitTranscript, Nat.pow_succ, Nat.mul_comm (2^k) 2,
        ← Nat.div_div_eq_div_mul, ih]
    by_cases h : q % 2 = 1 <;> simp [follow, h] <;> omega

/-- For positive depth below the factor, the operation count cannot be its multiple. -/
theorem countBelowFactor (q k : Nat) (hk : 0 < k) (hq : k < q) :
    ¬ q ∣ (labelledTurns q k).length := by
  rw [labelledLength]
  intro h
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd hk h)

/-- Conditional held-out coverage with tolerance delta/scale around target/scale.
    Positive counts are required for each reported stratum. -/
def CalibratedByGroup (groups : List Nat) (covered total : Nat → Nat)
    (target delta scale : Nat) : Prop :=
  0 < scale ∧ target ≤ scale ∧ ∀ g ∈ groups, 0 < total g ∧ covered g ≤ total g ∧
    target * total g ≤ scale * covered g + delta * total g ∧
    scale * covered g ≤ (target + delta) * total g

end BranchArchive
