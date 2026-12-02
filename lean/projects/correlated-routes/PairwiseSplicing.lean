import Std

/-!
# Pairwise splicing and necessary correlation across cuts

Byline: Dom the Developer

The variables are the original coordinates of a word. A fixed system contains
unary constraints and binary constraints on specified edges; satisfaction has
no extra global acceptance predicate and no auxiliary variables outside this
index type. The edge relation need not be symmetric and the index type need
not be finite.

If two words satisfy the system, whole groups of differing coordinates can be
switched between the words whenever no binary edge joins different groups of
differing coordinates. Common coordinates cannot transmit this distinction.
Consequently, a system whose solutions are exactly two distinct words must
cross every nontrivial cut of their differing coordinates.

This is an assignment theorem, not a claim about ordinary graph-walk counts,
factoring algorithms, or the cost of constructing a constraint system from N.
No finite graph edge-count theorem is asserted here.
-/

namespace PairwiseSplicing

universe u

/-- Satisfaction reads one variable in each unary predicate and two in each
binary predicate. The constraint data are fixed independently of the tested word. -/
def Satisfies {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (word : I → Bool) : Prop :=
  (∀ i, unary i (word i)) ∧
    ∀ i j, edge i j → binary i j (word i) (word j)

/-- True selects the first word and false selects the second. -/
def splice {I : Type u} (mask : I → Bool) (first second : I → Bool) : I → Bool :=
  fun i => if mask i then first i else second i

/-- Only edges whose two endpoints differ between the words need a shared
selection bit. Edges touching common coordinates impose no mask condition. -/
def NoDifferingEdgeSplit {I : Type u}
    (edge : I → I → Prop) (first second : I → Bool) (mask : I → Bool) : Prop :=
  ∀ i j, edge i j → first i ≠ second i → first j ≠ second j → mask i = mask j

/-- Every unary constraint survives arbitrary coordinatewise splicing. -/
theorem splice_satisfies_unary {I : Type u}
    (unary : I → Bool → Prop) (first second : I → Bool)
    (hfirst : ∀ i, unary i (first i)) (hsecond : ∀ i, unary i (second i))
    (mask : I → Bool) : ∀ i, unary i (splice mask first second i) := by
  intro i
  cases hm : mask i with
  | false => simpa [splice, hm] using hsecond i
  | true => simpa [splice, hm] using hfirst i

/-- A binary constraint also survives if two differing endpoints are never
selected from opposite words. A common endpoint needs no such condition. -/
theorem splice_satisfies_binary {I : Type u}
    (edge : I → I → Prop) (binary : I → I → Bool → Bool → Prop)
    (first second : I → Bool)
    (hfirst : ∀ i j, edge i j → binary i j (first i) (first j))
    (hsecond : ∀ i j, edge i j → binary i j (second i) (second j))
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    ∀ i j, edge i j →
      binary i j (splice mask first second i) (splice mask first second j) := by
  intro i j he
  by_cases hi : first i = second i
  · cases hmj : mask j with
    | false => simpa [splice, hi, hmj] using hsecond i j he
    | true => simpa [splice, hi, hmj] using hfirst i j he
  · by_cases hj : first j = second j
    · cases hmi : mask i with
      | false => simpa [splice, hj, hmi] using hsecond i j he
      | true => simpa [splice, hj, hmi] using hfirst i j he
    · have hm : mask i = mask j := hmask i j he hi hj
      cases hmj : mask j with
      | false => simpa [splice, hm, hmj] using hsecond i j he
      | true => simpa [splice, hm, hmj] using hfirst i j he

/-- The general pairwise splicing theorem. -/
theorem splice_satisfies {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hfirst : Satisfies unary edge binary first)
    (hsecond : Satisfies unary edge binary second)
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    Satisfies unary edge binary (splice mask first second) := by
  exact ⟨splice_satisfies_unary unary first second hfirst.1 hsecond.1 mask,
    splice_satisfies_binary edge binary first second hfirst.2 hsecond.2 mask hmask⟩

/-- The mask actually uses both words on coordinates where they differ. -/
def NontrivialOnDifferences {I : Type u}
    (first second : I → Bool) (mask : I → Bool) : Prop :=
  ∃ i j, first i ≠ second i ∧ first j ≠ second j ∧
    mask i = true ∧ mask j = false

/-- A nontrivial splice is a third word, distinct from both original words. -/
theorem nontrivial_splice_ne_both {I : Type u}
    (first second : I → Bool) (mask : I → Bool)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    splice mask first second ≠ first ∧ splice mask first second ≠ second := by
  obtain ⟨i, j, hi, hj, hmi, hmj⟩ := hnontrivial
  constructor
  · intro he
    have heval : second j = first j := by
      simpa [splice, hmj] using congrFun he j
    exact hj heval.symm
  · intro he
    have heval : first i = second i := by
      simpa [splice, hmi] using congrFun he i
    exact hi heval

/-- A nontrivial separator of differing coordinates creates an additional
satisfying assignment in every unary/binary system admitting the two words. -/
theorem nontrivial_separator_gives_third_solution {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hfirst : Satisfies unary edge binary first)
    (hsecond : Satisfies unary edge binary second)
    (mask : I → Bool)
    (hmask : NoDifferingEdgeSplit edge first second mask)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    ∃ word : I → Bool, Satisfies unary edge binary word ∧
      word ≠ first ∧ word ≠ second := by
  exact ⟨splice mask first second,
    splice_satisfies unary edge binary first second hfirst hsecond mask hmask,
    nontrivial_splice_ne_both first second mask hnontrivial⟩

/-- Exactly the two full assignments satisfy the local pairwise system. -/
def ExactlyTwoSolutions {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool) : Prop :=
  first ≠ second ∧ ∀ word : I → Bool,
    Satisfies unary edge binary word ↔ word = first ∨ word = second

/-- Exact-two systems have no nontrivial edge-separated splice of the
differing positions. This statement does not assume finite index sets. -/
theorem exactly_two_no_nontrivial_separator {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hexact : ExactlyTwoSolutions unary edge binary first second)
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    ¬ NontrivialOnDifferences first second mask := by
  intro hnontrivial
  have hfirst : Satisfies unary edge binary first :=
    (hexact.2 first).2 (Or.inl rfl)
  have hsecond : Satisfies unary edge binary second :=
    (hexact.2 second).2 (Or.inr rfl)
  obtain ⟨word, hw, hwfirst, hwsecond⟩ :=
    nontrivial_separator_gives_third_solution unary edge binary first second
      hfirst hsecond mask hmask hnontrivial
  rcases (hexact.2 word).1 hw with he | he
  · exact hwfirst he
  · exact hwsecond he

/-- Every nontrivial cut of the differing coordinates is crossed by an
actual binary-constraint edge with two differing endpoints. -/
theorem exactly_two_has_crossing_edge {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hexact : ExactlyTwoSolutions unary edge binary first second)
    (mask : I → Bool)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    ∃ i j, edge i j ∧ first i ≠ second i ∧ first j ≠ second j ∧
      mask i ≠ mask j := by
  apply Classical.byContradiction
  intro hnone
  have hmask : NoDifferingEdgeSplit edge first second mask := by
    intro i j he hi hj
    apply Classical.byContradiction
    intro hneq
    exact hnone ⟨i, j, he, hi, hj, hneq⟩
  exact exactly_two_no_nontrivial_separator unary edge binary first second
    hexact mask hmask hnontrivial

#print axioms splice_satisfies
#print axioms nontrivial_splice_ne_both
#print axioms nontrivial_separator_gives_third_solution
#print axioms exactly_two_no_nontrivial_separator
#print axioms exactly_two_has_crossing_edge

end PairwiseSplicing
