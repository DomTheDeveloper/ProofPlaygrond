import CorrelatedRoutes
import GraphSum

set_option autoImplicit false

/-!
# Recovering numeric outputs from the retained graph labels

Byline: Dom the Developer

This module joins the explicit graph representation to the exact sum decoder.
The arithmetic decoder reads only N and the graph's fixed/differing labels;
it never receives either original factor word or the graph's parity edges.
Constructing the correct graph from N efficiently remains an open obligation.
-/

namespace GraphDecoder

open CorrelatedRoutes GraphSum

def wordValue {width : Nat} (u : Word (Fin width)) : Nat :=
  bitsValue (List.ofFn u)

def retainedSum {width : Nat} (G : CorrelationGraph (Fin width)) : Nat :=
  tagsValue (List.ofFn G.fixed)

theorem fixed_labels_are_common_tags {width : Nat}
    (u v : Word (Fin width)) (j : Fin width) :
    List.ofFn (makeGraph u v j).fixed =
      commonTags (List.ofFn u) (List.ofFn v) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < width
  · simp [commonTags, hi, makeGraph, commonTag]
  · simp [commonTags, hi]

/-- The exact sum is already determined by pins and differing positions. -/
theorem retained_labels_determine_sum {width : Nat}
    (u v : Word (Fin width)) (j : Fin width) :
    retainedSum (makeGraph u v j) = wordValue u + wordValue v := by
  unfold retainedSum wordValue
  rw [fixed_labels_are_common_tags]
  exact tags_determine_sum _ _ (by simp)

/-- Decoding uses N and retained fixed/differing labels, with no parity edges. -/
def recoverFromGraph {width : Nat} (N : Nat)
    (G : CorrelationGraph (Fin width)) : Nat × Nat :=
  recoverFromSum N (retainedSum G)

theorem recover_from_graph_correct {width : Nat}
    (u v : Word (Fin width)) (j : Fin width)
    (huv : wordValue v ≤ wordValue u) :
    recoverFromGraph (wordValue u * wordValue v) (makeGraph u v j) =
      (wordValue u, wordValue v) := by
  unfold recoverFromGraph
  rw [retained_labels_determine_sum]
  exact recover_from_true_sum _ _ huv

/-- Only the retained labels matter to the arithmetic decoder. -/
theorem equal_fixed_labels_same_decoder {width : Nat} (N : Nat)
    (G H : CorrelationGraph (Fin width)) (h : G.fixed = H.fixed) :
    recoverFromGraph N G = recoverFromGraph N H := by
  simp [recoverFromGraph, retainedSum, h]

#print axioms recover_from_graph_correct

end GraphDecoder
