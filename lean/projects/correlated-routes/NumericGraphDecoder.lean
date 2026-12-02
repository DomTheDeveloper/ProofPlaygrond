import GraphDecoder
import ProductBitGraph

set_option autoImplicit false

/-!
# From retained bit-graph labels to the actual natural factors

Byline: Dom the Developer

The bit-reconstruction theorem connects the numeric values of original factor
words to their natural numbers. The final theorem composes that reconstruction
with the graph-label sum identity and exact sum/product decoder.

The decoder reads only N and retained graph labels. The graph construction
explicitly uses the supplied factors; no N-only label extraction is proved.
-/

namespace NumericGraphDecoder

open CorrelatedRoutes GraphSum GraphDecoder ProductBitGraph

theorem bit_value_low_bit (m : Nat) : bitValue (m.testBit 0) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hz | ho
  · simp [bitValue, Nat.testBit_zero, hz]
  · simp [bitValue, Nat.testBit_zero, ho]

/-- The first w bits reconstruct exactly the residue modulo 2^w. -/
theorem bits_value_of_test_bits (w m : Nat) :
    bitsValue (List.ofFn (fun i : Fin w => m.testBit i.val)) = m % 2 ^ w := by
  induction w generalizing m with
  | zero => simp [bitsValue, Nat.mod_one]
  | succ w ih =>
    rw [List.ofFn_succ]
    change bitValue (m.testBit 0) +
      2 * bitsValue (List.ofFn (fun i : Fin w => m.testBit (i.val + 1))) =
        m % 2 ^ (w + 1)
    have hshift : (fun i : Fin w => m.testBit (i.val + 1)) =
        (fun i : Fin w => (m / 2).testBit i.val) := by
      funext i
      exact Nat.testBit_succ m i.val
    rw [hshift, ih, bit_value_low_bit]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]

/-- A word wide enough to hold m reconstructs m exactly. -/
theorem word_value_test_bits {w m : Nat} (hm : m < 2 ^ w) :
    wordValue (fun i : Fin w => m.testBit i.val) = m := by
  unfold wordValue
  rw [bits_value_of_test_bits, Nat.mod_eq_of_lt hm]

theorem product_word_value {N m : Nat} (hm : m < 2 ^ width N) :
    wordValue (bits N m) = m :=
  word_value_test_bits hm

/-- All fixed/differing labels of the product-bit graph retain the true sum.
No differing-pivot condition is needed, so equal factors are included. -/
theorem retained_product_graph_sum {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (j : Position (p * q)) :
    retainedSum (makeProductGraph p q j).constraints = p + q := by
  have hfit := factors_fit_product_width hp hq
  change retainedSum (makeGraph (bits (p * q) p) (bits (p * q) q) j) = p + q
  rw [retained_labels_determine_sum,
    product_word_value hfit.1, product_word_value hfit.2]

/-- Complete numeric reconstruction from the retained graph, larger factor first.
The result holds for every pivot, including equal factors and pinned pivots. -/
theorem recover_product_graph {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : q ≤ p) (j : Position (p * q)) :
    recoverFromGraph (p * q) (makeProductGraph p q j).constraints = (p, q) := by
  unfold recoverFromGraph
  rw [retained_product_graph_sum hp hq j]
  exact recover_from_true_sum p q hpq

theorem recover_prime_product_graph {p q : Nat}
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q)
    (hpq : q ≤ p) (j : Position (p * q)) :
    recoverFromGraph (p * q) (makeProductGraph p q j).constraints = (p, q) :=
  recover_product_graph (by have := hp.1; omega) (by have := hq.1; omega) hpq j

theorem example_recover_143 :
    recoverFromGraph 143 (makeProductGraph 13 11 ⟨1, by decide⟩).constraints =
      (13, 11) :=
  recover_product_graph (by decide) (by decide) (by decide) ⟨1, by decide⟩

theorem example_recover_square :
    recoverFromGraph 9 (makeProductGraph 3 3 ⟨0, by decide⟩).constraints = (3, 3) :=
  recover_product_graph (by decide) (by decide) (by decide) ⟨0, by decide⟩

#print axioms bits_value_of_test_bits
#print axioms product_word_value
#print axioms retained_product_graph_sum
#print axioms recover_product_graph
#print axioms recover_prime_product_graph

end NumericGraphDecoder
