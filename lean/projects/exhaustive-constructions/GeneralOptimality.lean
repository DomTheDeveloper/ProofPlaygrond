import Std

/-!
# Finite connectivity, coverage, and the general table-cost bound

Byline: Dom the Developer

The central graph lemma is proved here from finite lists: if every Boolean cut
constant on the listed edges is constant on a duplicate-free vertex list,
then the vertex count is at most the edge count plus one. The proof actually
performs successive label-class merges. No graph-library cardinality theorem,
connectivity lower bound, or rank bound is assumed.

The coverage lemma similarly derives the bound from explicit lists of supports,
each containing at most two coordinates. A final interface combines these
proved counting lemmas. ModelLowerBound.lean derives its cut and coverage
premises for every exact truth-table system, and ModelUpperBound.lean supplies
the matching construction and full minimum theorem.
-/

namespace GeneralOptimality

universe u

variable {I : Type u} [DecidableEq I]

/-- Replace the entire label class of b by the current label of a. -/
def merge (labels : I → I) (a b : I) : I → I :=
  fun x => if labels x = labels b then labels a else labels x

/-- Successively identify the endpoints of every listed edge. -/
def mergeAll (labels : I → I) : List (I × I) → I → I
  | [] => labels
  | e :: rest => mergeAll (merge labels e.1 e.2) rest

/-- Existing label equalities are never broken. -/
theorem merge_preserves_equal (labels : I → I) (a b x y : I)
    (h : labels x = labels y) : merge labels a b x = merge labels a b y := by
  simp [merge, h]

theorem merge_identifies (labels : I → I) (a b : I) :
    merge labels a b a = merge labels a b b := by
  simp [merge]

theorem mergeAll_preserves_equal (labels : I → I) (edges : List (I × I))
    (x y : I) (h : labels x = labels y) :
    mergeAll labels edges x = mergeAll labels edges y := by
  induction edges generalizing labels with
  | nil => exact h
  | cons e rest ih =>
    exact ih (merge labels e.1 e.2) (merge_preserves_equal labels e.1 e.2 x y h)

/-- Every processed edge has equal final endpoint labels. -/
theorem mergeAll_identifies_edges (labels : I → I) (edges : List (I × I)) :
    ∀ e ∈ edges, mergeAll labels edges e.1 = mergeAll labels edges e.2 := by
  induction edges generalizing labels with
  | nil => simp
  | cons e rest ih =>
    intro f hf
    rcases List.mem_cons.mp hf with he | hf
    · subst f
      exact mergeAll_preserves_equal (merge labels e.1 e.2) rest e.1 e.2
        (merge_identifies labels e.1 e.2)
    · exact ih (merge labels e.1 e.2) f hf

def fixedVertices (vertices : List I) (labels : I → I) : List I :=
  vertices.filter (fun x => decide (labels x = x))

def fixedCount (vertices : List I) (labels : I → I) : Nat :=
  (fixedVertices vertices labels).length

/-- Every old fixed point survives a merge except possibly the single old
label of b. Neither idempotence nor a representative-list invariant is needed. -/
theorem fixed_subset_after_merge (vertices : List I) (labels : I → I) (a b : I) :
    fixedVertices vertices labels ⊆
      fixedVertices vertices (merge labels a b) ++ [labels b] := by
  intro x hx
  have hxv : x ∈ vertices := (List.mem_filter.mp hx).1
  have hxf : labels x = x := by simpa using (List.mem_filter.mp hx).2
  by_cases he : x = labels b
  · apply List.mem_append.mpr
    exact Or.inr (by simp [he])
  · apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_filter.mpr
    refine ⟨hxv, ?_⟩
    simp [merge, hxf, he]

/-- At most one fixed point is lost per listed edge. -/
theorem fixedCount_merge_bound (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (a b : I) :
    fixedCount vertices labels ≤ fixedCount vertices (merge labels a b) + 1 := by
  have hd : (fixedVertices vertices labels).Nodup := hnodup.filter _
  have hh := hd.length_le_of_subset (fixed_subset_after_merge vertices labels a b)
  simpa [fixedCount, List.length_append] using hh

theorem fixedCount_mergeAll_bound (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (edges : List (I × I)) :
    fixedCount vertices labels ≤ fixedCount vertices (mergeAll labels edges) + edges.length := by
  induction edges generalizing labels with
  | nil => simp [mergeAll]
  | cons e rest ih =>
    have hstep := fixedCount_merge_bound vertices hnodup labels e.1 e.2
    have hrest := ih (merge labels e.1 e.2)
    simp only [mergeAll, List.length_cons]
    omega

/-- A cut formulation of connectivity on an explicitly listed vertex set. -/
def CutConnected (vertices : List I) (edges : List (I × I)) : Prop :=
  ∀ mask : I → Bool,
    (∀ e ∈ edges, mask e.1 = mask e.2) →
      ∀ x ∈ vertices, ∀ y ∈ vertices, mask x = mask y

/-- The final merged labeling is constant on a cut-connected vertex set. -/
theorem cutConnected_final_labels_equal (vertices : List I) (edges : List (I × I))
    (hconnected : CutConnected vertices edges) (labels : I → I)
    (x : I) (hx : x ∈ vertices) (y : I) (hy : y ∈ vertices) :
    mergeAll labels edges x = mergeAll labels edges y := by
  let final := mergeAll labels edges
  let mask : I → Bool := fun z => decide (final z = final x)
  have hedge : ∀ e ∈ edges, mask e.1 = mask e.2 := by
    intro e he
    have hh := mergeAll_identifies_edges labels edges e he
    simp only [mask, final, hh]
  have hcut := hconnected mask hedge x hx y hy
  have hyx : final y = final x := by simpa [mask] using hcut.symm
  exact hyx.symm

/-- A constant labeling has at most one fixed point in a duplicate-free list. -/
theorem fixedCount_of_constant_le_one (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (hconstant : ∀ x ∈ vertices, ∀ y ∈ vertices, labels x = labels y) :
    fixedCount vertices labels ≤ 1 := by
  cases vertices with
  | nil => simp [fixedCount, fixedVertices]
  | cons a rest =>
    have hd : (fixedVertices (a :: rest) labels).Nodup := hnodup.filter _
    have hsub : fixedVertices (a :: rest) labels ⊆ [labels a] := by
      intro x hx
      have hxv : x ∈ a :: rest := (List.mem_filter.mp hx).1
      have hxf : labels x = x := by simpa using (List.mem_filter.mp hx).2
      have hh := hconstant x hxv a (by simp)
      exact List.mem_singleton.mpr (hxf.symm.trans hh)
    have hh := hd.length_le_of_subset hsub
    simpa [fixedCount] using hh

/-- Fully proved finite connected-graph lower bound, with repeated edges
allowed: connecting h distinct listed vertices requires at least h-1 edges. -/
theorem connected_vertex_edge_bound (vertices : List I) (hnodup : vertices.Nodup)
    (edges : List (I × I)) (hconnected : CutConnected vertices edges) :
    vertices.length ≤ edges.length + 1 := by
  have hstart : fixedCount vertices (fun x => x) = vertices.length := by
    simp [fixedCount, fixedVertices]
  have hmerge := fixedCount_mergeAll_bound vertices hnodup (fun x => x) edges
  have hend : fixedCount vertices (mergeAll (fun x => x) edges) ≤ 1 := by
    apply fixedCount_of_constant_le_one vertices hnodup
    intro x hx y hy
    exact cutConnected_final_labels_equal vertices edges hconnected (fun x => x) x hx y hy
  rw [hstart] at hmerge
  omega

omit [DecidableEq I] in
/-- Explicit supports of at most two coordinates have total length ≤2m. -/
theorem flatten_length_le_twice (supports : List (List I))
    (hsize : ∀ support ∈ supports, support.length ≤ 2) :
    supports.flatten.length ≤ 2 * supports.length := by
  induction supports with
  | nil => simp
  | cons support rest ih =>
    have hs := hsize support (by simp)
    have hr := ih (by intro xs hxs; exact hsize xs (by simp [hxs]))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

omit [DecidableEq I] in
/-- A covered duplicate-free common-coordinate list has at most 2m members. -/
theorem covered_vertices_bound (vertices : List I) (hnodup : vertices.Nodup)
    (supports : List (List I))
    (hsize : ∀ support ∈ supports, support.length ≤ 2)
    (hcoverage : vertices ⊆ supports.flatten) :
    vertices.length ≤ 2 * supports.length := by
  exact Nat.le_trans (hnodup.length_le_of_subset hcoverage)
    (flatten_length_le_twice supports hsize)

def optimalCost (h c : Nat) : Nat := h - 1 + (c + 1) / 2

theorem cost_lower_bound_from_counts (h c dd other : Nat)
    (hconnect : h ≤ dd + 1) (hcover : c ≤ 2 * other) :
    optimalCost h c ≤ dd + other := by
  unfold optimalCost
  omega

/-- Combinatorial interface for arbitrary active-table systems. The graph and
coverage premises are explicit; both numerical lower bounds are derived here. -/
theorem pairwise_table_cost_lower_bound
    (differing common : List I) (hd : differing.Nodup) (hc : common.Nodup)
    (ddEdges : List (I × I)) (otherSupports : List (List I))
    (hconnect : CutConnected differing ddEdges)
    (hsize : ∀ support ∈ otherSupports, support.length ≤ 2)
    (hcover : common ⊆ otherSupports.flatten) :
    optimalCost differing.length common.length ≤ ddEdges.length + otherSupports.length := by
  exact cost_lower_bound_from_counts _ _ _ _
    (connected_vertex_edge_bound differing hd ddEdges hconnect)
    (covered_vertices_bound common hc otherSupports hsize hcover)

/-- Pairing c common bits uses floor(c/2) binary pins and c mod 2 unary pins. -/
theorem pair_pin_cost (c : Nat) : c / 2 + c % 2 = (c + 1) / 2 := by omega

/-- The XOR-tree-plus-paired-pins construction attains the numerical bound.
This arithmetic identity is not a replacement for construction correctness. -/
theorem tree_and_pair_pin_cost (h c : Nat) :
    (h - 1) + (c / 2 + c % 2) = optimalCost h c := by
  simp [optimalCost, pair_pin_cost]

theorem saving_over_unary_pins (h c : Nat) :
    (h - 1 + c) - optimalCost h c = c / 2 := by
  unfold optimalCost
  omega

theorem optimalCost_efficiency (h c : Nat) (hpos : 1 ≤ h) :
    (h + c) / 2 ≤ optimalCost h c ∧ optimalCost h c ≤ h + c - 1 := by
  unfold optimalCost
  omega

theorem optimalCost_no_common (h : Nat) : optimalCost h 0 = h - 1 := by
  simp [optimalCost]

theorem optimalCost_no_differing (c : Nat) : optimalCost 0 c = (c + 1) / 2 := by
  simp [optimalCost]

#print axioms connected_vertex_edge_bound
#print axioms covered_vertices_bound
#print axioms pairwise_table_cost_lower_bound

end GeneralOptimality
