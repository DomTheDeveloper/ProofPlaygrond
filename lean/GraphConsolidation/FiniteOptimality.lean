import GraphConsolidation.ModelUpperBound

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Exhaustive finite optimality certificates

Byline: Dom the Developer

Adapted from `projects/exhaustive-constructions/FiniteOptimality.lean`.
The checker definitions and finite theorem statements are preserved. The
four-bit certificate follows from a proof for every width using the structural
table construction and lower bound, which are independent of this checker.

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

/-- Projection tables can become inactive at selected scopes. Every active
table belongs to a selected scope. -/
theorem activeCount_le_selected {n : Nat} (u v : Word n) (support : Scope n → Bool) :
    activeCount (fromSupport u v support) ≤ selectedCount support := by
  apply List.countP_mono_left
  intro s _ active
  cases hs : support s with
  | true => rfl
  | false =>
    cases s <;> simp [activeAt, fromSupport, atomScope, hs] at active

/-- The finite Boolean checks recognize the exact mathematical optimum, in
both directions. Normalizing the optimal system supplies an upper witness. -/
theorem checks_iff_optimal {n : Nat} (u v : Word n) (K : Nat) :
    (lowerCheck u v K = true ∧ upperCheck u v K = true) ↔ OptimalCost u v K := by
  constructor
  · rintro ⟨hl, hu⟩
    exact checked_minimum u v K hl hu
  · rintro ⟨lower, S, hex, hcost⟩
    constructor
    · apply List.all_eq_true.mpr
      intro s _
      cases h : exactB (fromSupport u v s) u v with
      | false => simp
      | true =>
        have bound := Nat.le_trans (lower _ ((exact_b_iff _ _ _).mp h))
          (activeCount_le_selected u v s)
        simp [bound]
    · apply List.any_eq_true.mpr
      refine ⟨activeAt S, every_support_listed _, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_trans (normalization_cost_le S u v) (Nat.le_of_eq hcost),
        (exact_b_iff _ _ _).mpr (normalization_preserves_exact_solutions S u v hex)⟩

/-- This derivation uses the constructive width formula and the universal
lower bound from the underlying table model. -/
theorem distinct_optimal {n : Nat} (u v : Word n) (hne : u ≠ v) :
    OptimalCost u v (predictedCost u v) := by
  have he : (fun i : Fin n => u i != v i) = (fun i : Fin n => decide (u i ≠ v i)) := by
    funext i
    cases u i <;> cases v i <;> rfl
  have hd : hamming u v = (ModelLowerBound.differing u v).length := by
    simp only [hamming, ModelLowerBound.differing, List.countP_eq_length_filter, he]
  obtain ⟨S, hs, size, minimal⟩ := ModelUpperBound.exact_minimum_by_width u v hne
  have cost : activeCount S = predictedCost u v := by
    simpa only [predictedCost, hd] using size
  exact ⟨fun T ht => cost ▸ minimal T ht, S, hs, cost⟩

/-- Every enumerated ordered pair passes its check, for every finite width.
This proves the return value of the checker without executing the search. -/
theorem all_pairs_checked (n : Nat) : allPairsCheck n = true := by
  apply List.all_eq_true.mpr
  intro u _
  apply List.all_eq_true.mpr
  intro v _
  by_cases he : u = v
  · simp [(word_eq_iff u v).mpr he]
  · obtain ⟨hl,hu⟩ := (checks_iff_optimal u v _).mpr (distinct_optimal u v he)
    simp [hl, hu]

theorem all_one_bit_pairs_checked : allPairsCheck 1 = true := all_pairs_checked 1
theorem all_two_bit_pairs_checked : allPairsCheck 2 = true := all_pairs_checked 2
theorem all_three_bit_pairs_checked : allPairsCheck 3 = true := all_pairs_checked 3
theorem all_four_bit_pairs_checked : allPairsCheck 4 = true := all_pairs_checked 4

/-- For N=15, the original input has four positions and factor words 3,5.
The cost minimum is two tables among ALL arbitrary unary/binary systems. -/
theorem factor_words_of_15_optimal :
    OptimalCost (natWord 4 3) (natWord 4 5) 2 := by
  exact distinct_optimal _ _ (by intro eq; have := congrFun eq (1 : Fin 4); contradiction)

theorem every_pair_through_four_bits_optimal (n : Nat) (hn : 1 ≤ n ∧ n ≤ 4)
    (u v : Word n) (huv : u ≠ v) : OptimalCost u v (predictedCost u v) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact all_pairs_check_implies_optimal 1 all_one_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 2 all_two_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 3 all_three_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 4 all_four_bit_pairs_checked u v huv

end FiniteOptimality
