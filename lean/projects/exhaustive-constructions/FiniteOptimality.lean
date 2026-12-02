import ExhaustiveModel

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Exhaustive finite optimality certificates

Byline: Dom the Developer

Every original unary/binary table is covered by ExhaustiveModel. Normalization
reduces optimality to all supports of target-projection tables. The tests below
enumerate every word and support. Cost counts active relation tables, not time
to construct a graph from N.
-/

namespace FiniteOptimality
open ExhaustiveModel

def allWords (n : Nat) : List (Word n) := enumFunctions (List.finRange n)
def allSupportFunctions (n : Nat) : List (Scope n → Bool) := enumFunctions (allScopes n)

theorem every_word_listed {n : Nat} (x : Word n) : x ∈ allWords n :=
  enum_functions_complete _ (fun _ => List.mem_finRange _) x
theorem every_support_listed {n : Nat} (s : Scope n → Bool) : s ∈ allSupportFunctions n :=
  enum_functions_complete _ every_scope_listed s

def wordEq {n : Nat} (x y : Word n) : Bool :=
  (List.finRange n).all (fun i => x i == y i)
theorem word_eq_iff {n : Nat} (x y : Word n) : wordEq x y = true ↔ x = y := by
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))
  · intro h
    subst y
    simp [wordEq]

def satisfiesB {n : Nat} (S : System n) (x : Word n) : Bool :=
  (allScopes n).all (fun s => acceptsAt S s x)
theorem satisfies_b_iff {n : Nat} (S : System n) (x : Word n) :
    satisfiesB S x = true ↔ Satisfies S x := by
  constructor
  · intro h s
    exact (List.all_eq_true.mp h) s (every_scope_listed s)
  · intro h
    exact List.all_eq_true.mpr (fun s _ => h s)

def exactB {n : Nat} (S : System n) (u v : Word n) : Bool :=
  (allWords n).all (fun x => satisfiesB S x == (wordEq x u || wordEq x v))
theorem exact_b_iff {n : Nat} (S : System n) (u v : Word n) :
    exactB S u v = true ↔ ExactSolutions S u v := by
  constructor
  · intro h x
    have he := beq_iff_eq.mp ((List.all_eq_true.mp h) x (every_word_listed x))
    rw [← satisfies_b_iff, he, Bool.or_eq_true, word_eq_iff, word_eq_iff]
  · intro h
    apply List.all_eq_true.mpr
    intro x _
    apply beq_iff_eq.mpr
    have he : (satisfiesB S x = true) ↔ (wordEq x u || wordEq x v) = true := by
      rw [satisfies_b_iff, Bool.or_eq_true, word_eq_iff, word_eq_iff]
      exact h x
    cases ha : satisfiesB S x <;> cases hb : (wordEq x u || wordEq x v) <;>
      simp_all

def selectedCount {n : Nat} (support : Scope n → Bool) : Nat :=
  (allScopes n).countP support
def lowerCheck {n : Nat} (u v : Word n) (K : Nat) : Bool :=
  (allSupportFunctions n).all (fun support =>
    decide (K ≤ selectedCount support) || !(exactB (fromSupport u v support) u v))

theorem lower_check_all_systems {n : Nat} (u v : Word n) (K : Nat)
    (hcheck : lowerCheck u v K = true) (S : System n)
    (hexact : ExactSolutions S u v) : K ≤ activeCount S := by
  have hnorm := normalization_preserves_exact_solutions S u v hexact
  have hex : exactB (fromSupport u v (activeAt S)) u v = true :=
    (exact_b_iff _ _ _).mpr hnorm
  have hrow := (List.all_eq_true.mp hcheck) (activeAt S)
    (every_support_listed (activeAt S))
  rw [hex] at hrow
  simp only [Bool.not_true, Bool.or_false] at hrow
  exact of_decide_eq_true hrow

def upperCheck {n : Nat} (u v : Word n) (K : Nat) : Bool :=
  (allSupportFunctions n).any (fun support =>
    decide (activeCount (fromSupport u v support) ≤ K) &&
      exactB (fromSupport u v support) u v)
theorem upper_check_witness {n : Nat} (u v : Word n) (K : Nat)
    (hcheck : upperCheck u v K = true) :
    ∃ S : System n, ExactSolutions S u v ∧ activeCount S ≤ K := by
  obtain ⟨support, _, hs⟩ := List.any_eq_true.mp hcheck
  have hh : decide (activeCount (fromSupport u v support) ≤ K) = true ∧
      exactB (fromSupport u v support) u v = true := by
    simpa only [Bool.and_eq_true] using hs
  exact ⟨fromSupport u v support, (exact_b_iff _ _ _).mp hh.2,
    of_decide_eq_true hh.1⟩

def OptimalCost {n : Nat} (u v : Word n) (K : Nat) : Prop :=
  (∀ S : System n, ExactSolutions S u v → K ≤ activeCount S) ∧
    ∃ S : System n, ExactSolutions S u v ∧ activeCount S = K
theorem checked_minimum {n : Nat} (u v : Word n) (K : Nat)
    (hl : lowerCheck u v K = true) (hu : upperCheck u v K = true) :
    OptimalCost u v K := by
  refine ⟨lower_check_all_systems u v K hl, ?_⟩
  obtain ⟨S, hs, hupper⟩ := upper_check_witness u v K hu
  have hlower := lower_check_all_systems u v K hl S hs
  exact ⟨S, hs, by omega⟩

def hamming {n : Nat} (u v : Word n) : Nat :=
  (List.finRange n).countP (fun i => u i != v i)
def predictedCost {n : Nat} (u v : Word n) : Nat :=
  let h := hamming u v
  h - 1 + (n - h + 1) / 2
def allPairsCheck (n : Nat) : Bool :=
  (allWords n).all (fun u => (allWords n).all (fun v =>
    wordEq u v ||
      (lowerCheck u v (predictedCost u v) && upperCheck u v (predictedCost u v))))
theorem all_pairs_check_implies_optimal (n : Nat) (hcheck : allPairsCheck n = true)
    (u v : Word n) (huv : u ≠ v) : OptimalCost u v (predictedCost u v) := by
  have hr := (List.all_eq_true.mp ((List.all_eq_true.mp hcheck) u
    (every_word_listed u))) v (every_word_listed v)
  have heq : wordEq u v = false := by
    cases h : wordEq u v
    · rfl
    · exact False.elim (huv ((word_eq_iff u v).mp h))
  have hb : lowerCheck u v (predictedCost u v) = true ∧
      upperCheck u v (predictedCost u v) = true := by simpa [heq] using hr
  exact checked_minimum u v _ hb.1 hb.2

theorem all_one_bit_pairs_checked : allPairsCheck 1 = true := by decide
theorem all_two_bit_pairs_checked : allPairsCheck 2 = true := by decide
theorem all_three_bit_pairs_checked : allPairsCheck 3 = true := by decide
theorem all_four_bit_pairs_checked : allPairsCheck 4 = true := by decide

/-- For N=15, the original input has four positions and factor words 3,5.
The cost minimum is two tables among ALL arbitrary unary/binary systems. -/
theorem factor_words_of_15_optimal :
    OptimalCost (natWord 4 3) (natWord 4 5) 2 := by
  apply checked_minimum
  · decide
  · decide

theorem every_pair_through_four_bits_optimal (n : Nat) (hn : 1 ≤ n ∧ n ≤ 4)
    (u v : Word n) (huv : u ≠ v) : OptimalCost u v (predictedCost u v) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact all_pairs_check_implies_optimal 1 all_one_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 2 all_two_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 3 all_three_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 4 all_four_bit_pairs_checked u v huv

end FiniteOptimality
