import Std

/-!
# Exactly two correlated bit assignments on the original vertices

Byline: Dom the Developer

Given two distinct Boolean words, choose one EXISTING differing coordinate as
pivot. Common coordinates receive unary pins; other differing coordinates have
an XOR relation to that pivot. There are no additional Boolean variables or
vertices. The graph data are explicit, and the decoder receives only that
graph and the chosen value of its existing pivot bit.

The conclusion concerns two globally consistent assignments, or their emitted
bit sequences. It does not assert two ordinary topological paths. Constructing
the graph uses the supplied words u and v, and no N-only extraction or blind
factor-recovery algorithm is asserted here.
-/

namespace CorrelatedRoutes

abbrev Word (I : Type) := I → Bool

/-- Vertex set is exactly I. `none` means an XOR relation to the existing pivot.
There is no extra selector vertex. `parity` is ignored at pinned coordinates. -/
structure CorrelationGraph (I : Type) where
  pivot : I
  fixed : I → Option Bool
  parity : I → Bool

/-- Actual edges join differing coordinates to the existing pivot vertex.
The pivot's own parity equation is a tautology and is not a self-loop. -/
def Edge {I : Type} (G : CorrelationGraph I) (i k : I) : Prop :=
  i ≠ G.pivot ∧ k = G.pivot ∧ G.fixed i = none

/-- Build graph data from the two supplied words and a chosen pivot. -/
def makeGraph {I : Type} (u v : Word I) (j : I) : CorrelationGraph I where
  pivot := j
  fixed := fun i => if u i = v i then some (u i) else none
  parity := fun i => if u i = v i then false else u i ^^ u j

/-- The pivot is free; its self-equation is x_j XOR x_j = false. -/
def WellFormed {I : Type} (G : CorrelationGraph I) : Prop :=
  G.fixed G.pivot = none ∧ G.parity G.pivot = false

/-- Decoder uses only retained graph data and the existing pivot's chosen bit. -/
def decode {I : Type} (G : CorrelationGraph I) (pivotBit : Bool) : Word I :=
  fun i => match G.fixed i with
    | some bit => bit
    | none => G.parity i ^^ pivotBit

/-- Unary pins and binary XOR constraints on the original coordinates. -/
def Consistent {I : Type} (G : CorrelationGraph I) (x : Word I) : Prop :=
  ∀ i : I, match G.fixed i with
    | some bit => x i = bit
    | none => (x i ^^ x G.pivot) = G.parity i

private theorem xor_cancel : ∀ a b : Bool, (a ^^ b) ^^ b = a := by decide

private theorem xor_solve : ∀ a b c : Bool, (a ^^ b) = c → a = (c ^^ b) := by decide

private theorem xor_recover_changed :
    ∀ a b c d : Bool, a ≠ b → c ≠ d → ((a ^^ c) ^^ d) = b := by decide

private theorem bool_two_choices :
    ∀ a b x : Bool, a ≠ b → x = a ∨ x = b := by decide

theorem differing_pivot_exists {I : Type} (u v : Word I) (h : u ≠ v) :
    ∃ j : I, u j ≠ v j := by
  classical
  apply Classical.byContradiction
  intro hnone
  apply h
  funext i
  apply Classical.byContradiction
  intro hi
  exact hnone ⟨i, hi⟩

theorem make_graph_well_formed {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) : WellFormed (makeGraph u v j) := by
  simp [WellFormed, makeGraph, hj]

theorem decode_pivot {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) : decode G b G.pivot = b := by
  simp [decode, hG.1, hG.2]

/-- Every consistent word is completely determined by its pivot bit. -/
theorem consistent_determined_by_pivot {I : Type} (G : CorrelationGraph I)
    (x : Word I) (hx : Consistent G x) : x = decode G (x G.pivot) := by
  funext i
  have hi := hx i
  cases hfixed : G.fixed i with
  | none =>
    simp only [hfixed] at hi
    simpa [decode, hfixed] using xor_solve (x i) (x G.pivot) (G.parity i) hi
  | some bit =>
    simpa [decode, hfixed] using hi

/-- Direct propagation satisfies every retained graph constraint. -/
theorem decode_consistent {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) : Consistent G (decode G b) := by
  intro i
  have hj := decode_pivot G hG b
  cases hfixed : G.fixed i with
  | none =>
    simp only [hj]
    simp [decode, hfixed]
  | some bit => simp [decode, hfixed]

/-- Exactly one consistent completion exists for each choice of pivot bit. -/
theorem unique_completion_for_pivot {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) :
    ∃ x : Word I, Consistent G x ∧ x G.pivot = b ∧
      ∀ y : Word I, Consistent G y → y G.pivot = b → y = x := by
  refine ⟨decode G b, decode_consistent G hG b, decode_pivot G hG b, ?_⟩
  intro y hy hyj
  have he := consistent_determined_by_pivot G y hy
  simpa [hyj] using he

theorem equal_pivot_forces_equal_words {I : Type} (G : CorrelationGraph I)
    {x y : Word I} (hx : Consistent G x) (hy : Consistent G y)
    (hxy : x G.pivot = y G.pivot) : x = y := by
  calc
    x = decode G (x G.pivot) := consistent_determined_by_pivot G x hx
    _ = decode G (y G.pivot) := by rw [hxy]
    _ = y := (consistent_determined_by_pivot G y hy).symm

theorem two_decodings_are_distinct {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) : decode G false ≠ decode G true := by
  intro he
  have hj := congrFun he G.pivot
  rw [decode_pivot G hG false, decode_pivot G hG true] at hj
  cases hj

/-- Decoding with u's pivot bit gives u; no copy of u is passed to the decoder. -/
theorem decode_to_u {I : Type} (u v : Word I) (j : I) :
    decode (makeGraph u v j) (u j) = u := by
  funext i
  by_cases hi : u i = v i
  · simp [decode, makeGraph, hi]
  · simp [decode, makeGraph, hi]

/-- Decoding with v's pivot bit gives v, including all differing coordinates. -/
theorem decode_to_v {I : Type} (u v : Word I) (j : I) (hj : u j ≠ v j) :
    decode (makeGraph u v j) (v j) = v := by
  funext i
  by_cases hi : u i = v i
  · simp [decode, makeGraph, hi]
  · simpa [decode, makeGraph, hi] using
      xor_recover_changed (u i) (v i) (u j) (v j) hi hj

/-- Exactness: the complete assignment set is {u,v}; there are no mixed words. -/
theorem consistent_iff_two_words {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) (x : Word I) :
    Consistent (makeGraph u v j) x ↔ x = u ∨ x = v := by
  have hG := make_graph_well_formed u v j hj
  constructor
  · intro hx
    have he := consistent_determined_by_pivot (makeGraph u v j) x hx
    change x = decode (makeGraph u v j) (x j) at he
    rcases bool_two_choices (u j) (v j) (x j) hj with hu | hv
    · rw [hu, decode_to_u] at he
      exact Or.inl he
    · rw [hv, decode_to_v u v j hj] at he
      exact Or.inr he
  · intro hx
    rcases hx with hu | hv
    · rw [hu]
      have h := decode_consistent (makeGraph u v j) hG (u j)
      simpa [decode_to_u] using h
    · rw [hv]
      have h := decode_consistent (makeGraph u v j) hG (v j)
      simpa [decode_to_v u v j hj] using h

def ExactlyTwoAssignments {I : Type} (G : CorrelationGraph I) : Prop :=
  ∃ x y : Word I,
    x ≠ y ∧ Consistent G x ∧ Consistent G y ∧
      ∀ z : Word I, Consistent G z → z = x ∨ z = y

/-- Any graph with a free existing pivot has exactly two assignments. -/
theorem exactly_two_assignments {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) : ExactlyTwoAssignments G := by
  refine ⟨decode G false, decode G true, two_decodings_are_distinct G hG,
    decode_consistent G hG false, decode_consistent G hG true, ?_⟩
  intro z hz
  have he := consistent_determined_by_pivot G z hz
  cases hb : z G.pivot with
  | false => exact Or.inl (by simpa [hb] using he)
  | true => exact Or.inr (by simpa [hb] using he)

/-- Every pair of distinct words has an exact graph on its original positions. -/
theorem every_distinct_pair_has_exact_representation {I : Type} (u v : Word I)
    (huv : u ≠ v) : ∃ j : I,
      WellFormed (makeGraph u v j) ∧
      ExactlyTwoAssignments (makeGraph u v j) ∧
      ∀ x : Word I, Consistent (makeGraph u v j) x ↔ x = u ∨ x = v := by
  obtain ⟨j, hj⟩ := differing_pivot_exists u v huv
  have hG := make_graph_well_formed u v j hj
  exact ⟨j, hG, exactly_two_assignments _ hG, consistent_iff_two_words u v j hj⟩

/-- Read decoded coordinates in any supplied order. This is an emission
sequence, not an ordinary topological graph path. -/
def emitAlong {I : Type} (G : CorrelationGraph I) (b : Bool)
    (order : List I) : List Bool := order.map (decode G b)

theorem emit_along_u {I : Type} (u v : Word I) (j : I) (order : List I) :
    emitAlong (makeGraph u v j) (u j) order = order.map u := by
  simp [emitAlong, decode_to_u]

theorem emit_along_v {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) (order : List I) :
    emitAlong (makeGraph u v j) (v j) order = order.map v := by
  simp [emitAlong, decode_to_v u v j hj]

/-- Canonical full-word emission, on exactly the width-many original vertices. -/
def fullSequence {width : Nat} (G : CorrelationGraph (Fin width))
    (b : Bool) : List Bool := List.ofFn (decode G b)

theorem full_sequence_length {width : Nat} (G : CorrelationGraph (Fin width))
    (b : Bool) : (fullSequence G b).length = width := by
  simp [fullSequence]

theorem full_sequence_u {width : Nat} (u v : Word (Fin width)) (j : Fin width) :
    fullSequence (makeGraph u v j) (u j) = List.ofFn u := by
  simp [fullSequence, decode_to_u]

theorem full_sequence_v {width : Nat} (u v : Word (Fin width))
    (j : Fin width) (hj : u j ≠ v j) :
    fullSequence (makeGraph u v j) (v j) = List.ofFn v := by
  simp [fullSequence, decode_to_v u v j hj]

theorem full_sequences_distinct {width : Nat} (G : CorrelationGraph (Fin width))
    (hG : WellFormed G) : fullSequence G false ≠ fullSequence G true := by
  intro he
  have hget := congrArg (fun xs : List Bool => xs[G.pivot.val]?) he
  have hbits : decode G false G.pivot = decode G true G.pivot := by
    simpa [fullSequence, G.pivot.isLt] using hget
  rw [decode_pivot G hG false, decode_pivot G hG true] at hbits
  cases hbits

#print axioms consistent_iff_two_words
#print axioms unique_completion_for_pivot
#print axioms exactly_two_assignments
#print axioms every_distinct_pair_has_exact_representation
#print axioms full_sequences_distinct

end CorrelatedRoutes
