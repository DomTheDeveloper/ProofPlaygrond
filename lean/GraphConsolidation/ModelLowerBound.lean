import GraphConsolidation.ExhaustiveModel
import GraphConsolidation.GeneralOptimality
/-!
# Universal lower bound for active unary/binary relation tables
Byline: Dom the Developer

This file links the complete truth-table model to the proved finite graph and
coverage inequalities. Cut connectivity and common-coordinate coverage are
derived from ExactSolutions, not added as hypotheses of the final theorem.
-/

namespace ModelLowerBound
open ExhaustiveModel GeneralOptimality

def differing {n : Nat} (u v : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (u i ≠ v i))
def common {n : Nat} (u v : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (u i = v i))

@[simp] theorem differing_self {n : Nat} (u : Word n) : differing u u = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  simp

@[simp] theorem common_self {n : Nat} (u : Word n) : common u u = List.finRange n := by
  apply List.filter_eq_self.mpr
  intro i hi
  simp

theorem differing_common_partition {n : Nat} (u v : Word n) :
    (differing u v).length + (common u v).length = n := by
  have hh := List.length_eq_countP_add_countP (fun i : Fin n => decide (u i ≠ v i))
    (l := List.finRange n)
  simpa [differing, common, List.countP_eq_length_filter] using hh.symm

theorem common_length_eq_width_sub_differing {n : Nat} (u v : Word n) :
    (common u v).length = n - (differing u v).length := by
  have hh := differing_common_partition u v
  omega
def scopeVars {n : Nat} : Scope n → List (Fin n)
  | .unary i => [i]
  | .binary p => [p.first, p.second]
def isDD {n : Nat} (u v : Word n) : Scope n → Bool
  | .unary _ => false
  | .binary p => decide (u p.first ≠ v p.first ∧ u p.second ≠ v p.second)
def activeScopes {n : Nat} (S : System n) : List (Scope n) :=
  (allScopes n).filter (activeAt S)
def ddScopes {n : Nat} (S : System n) (u v : Word n) : List (Scope n) :=
  (activeScopes S).filter (isDD u v)
def otherScopes {n : Nat} (S : System n) (u v : Word n) : List (Scope n) :=
  (activeScopes S).filter (fun s => !(isDD u v s))
def scopeEdge {n : Nat} : Scope n → Fin n × Fin n
  | .unary i => (i, i)
  | .binary p => (p.first, p.second)
def ddEdges {n : Nat} (S : System n) (u v : Word n) : List (Fin n × Fin n) :=
  (ddScopes S u v).map scopeEdge
def otherSupports {n : Nat} (S : System n) (u v : Word n) : List (List (Fin n)) :=
  (otherScopes S u v).map scopeVars
def splice {n : Nat} (mask : Fin n → Bool) (u v : Word n) : Word n :=
  fun i => if mask i then u i else v i

theorem splice_satisfies {n : Nat} (S : System n) (u v : Word n)
    (hu : Satisfies S u) (hv : Satisfies S v) (mask : Fin n → Bool)
    (hmask : ∀ p : Pair n, activeAt S (.binary p) = true →
      u p.first ≠ v p.first → u p.second ≠ v p.second → mask p.first = mask p.second) :
    Satisfies S (splice mask u v) := by
  intro s
  cases ha : activeAt S s with
  | false => exact inactive_accepts S s _ ha
  | true =>
    cases s with
    | unary i =>
      cases hm : mask i with
      | false => simpa [acceptsAt, rowAt, splice, hm] using hv (.unary i)
      | true => simpa [acceptsAt, rowAt, splice, hm] using hu (.unary i)
    | binary p =>
      by_cases hi : u p.first = v p.first
      · cases hm : mask p.second with
        | false => simpa [acceptsAt, rowAt, splice, hi, hm] using hv (.binary p)
        | true => simpa [acceptsAt, rowAt, splice, hi, hm] using hu (.binary p)
      · by_cases hj : u p.second = v p.second
        · cases hm : mask p.first with
          | false => simpa [acceptsAt, rowAt, splice, hj, hm] using hv (.binary p)
          | true => simpa [acceptsAt, rowAt, splice, hj, hm] using hu (.binary p)
        · have hm := hmask p ha hi hj
          cases hjm : mask p.second with
          | false => simpa [acceptsAt, rowAt, splice, hm, hjm] using hv (.binary p)
          | true => simpa [acceptsAt, rowAt, splice, hm, hjm] using hu (.binary p)

theorem dd_cut_connected {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) : CutConnected (differing u v) (ddEdges S u v) := by
  intro mask hmask i hi j hj
  have hdi : u i ≠ v i := by simpa using (List.mem_filter.mp hi).2
  have hdj : u j ≠ v j := by simpa using (List.mem_filter.mp hj).2
  have hu := (hexact u).2 (Or.inl rfl)
  have hv := (hexact v).2 (Or.inr rfl)
  have hs : Satisfies S (splice mask u v) := by
    apply splice_satisfies S u v hu hv mask
    intro p hp hpfirst hpsecond
    have hscope : Scope.binary p ∈ ddScopes S u v := by
      apply List.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · exact List.mem_filter.mpr ⟨every_scope_listed _, hp⟩
      · simp [isDD, hpfirst, hpsecond]
    exact hmask (p.first, p.second) (List.mem_map.mpr ⟨.binary p, hscope, rfl⟩)
  rcases (hexact _).1 hs with he | he
  · have hei := congrFun he i
    have hej := congrFun he j
    cases hmi : mask i <;> cases hmj : mask j <;> simp_all [splice]
  · have hei := congrFun he i
    have hej := congrFun he j
    cases hmi : mask i <;> cases hmj : mask j <;> simp_all [splice]

/-- Flipping an untouched common coordinate would create a third solution. -/
theorem common_occurs_active {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) (i : Fin n) (hcommon : u i = v i) :
    ∃ s : Scope n, activeAt S s = true ∧ i ∈ scopeVars s := by
  apply Classical.byContradiction
  intro hnone
  let flipped : Word n := fun j => if j = i then !(u j) else u j
  have hu := (hexact u).2 (Or.inl rfl)
  have hflipped : Satisfies S flipped := by
    intro s
    cases ha : activeAt S s with
    | false => exact inactive_accepts S s flipped ha
    | true =>
      have hi : i ∉ scopeVars s := by intro hm; exact hnone ⟨s, ha, hm⟩
      cases s with
      | unary j =>
        have hji : j ≠ i := by intro he; subst j; exact hi (by simp [scopeVars])
        simpa [acceptsAt, rowAt, flipped, hji] using hu (.unary j)
      | binary p =>
        have hfirst : p.first ≠ i := by
          intro he
          exact hi (by simp [scopeVars, ← he])
        have hsecond : p.second ≠ i := by
          intro he
          exact hi (by simp [scopeVars, ← he])
        simpa [acceptsAt, rowAt, flipped, hfirst, hsecond] using hu (.binary p)
  rcases (hexact flipped).1 hflipped with he | he
  · have hh := congrFun he i
    cases hb : u i <;> simp [flipped, hb] at hh
  · have hh := congrFun he i
    cases hb : u i <;> simp [flipped, ← hcommon, hb] at hh

theorem common_scope_not_dd {n : Nat} (u v : Word n) (i : Fin n)
    (hcommon : u i = v i) (s : Scope n) (hm : i ∈ scopeVars s) :
    isDD u v s = false := by
  cases s with
  | unary j => rfl
  | binary p =>
    have hwhere : i = p.first ∨ i = p.second := by simpa [scopeVars] using hm
    rcases hwhere with he | he
    · subst i
      simp [isDD, hcommon]
    · subst i
      simp [isDD, hcommon]

theorem common_covered {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) : common u v ⊆ (otherSupports S u v).flatten := by
  intro i hi
  have hcommon : u i = v i := by simpa using (List.mem_filter.mp hi).2
  obtain ⟨s, ha, hmember⟩ := common_occurs_active S u v hexact i hcommon
  have hnotdd := common_scope_not_dd u v i hcommon s hmember
  have hs : s ∈ otherScopes S u v := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_filter.mpr ⟨every_scope_listed s, ha⟩, by simp [hnotdd]⟩
  exact List.mem_flatten.mpr ⟨scopeVars s, List.mem_map.mpr ⟨s, hs, rfl⟩, hmember⟩

theorem other_support_size {n : Nat} (S : System n) (u v : Word n) :
    ∀ support ∈ otherSupports S u v, support.length ≤ 2 := by
  intro support hs
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
  cases s <;> simp [scopeVars]

theorem partition_cost {n : Nat} (S : System n) (u v : Word n) :
    (ddEdges S u v).length + (otherSupports S u v).length = activeCount S := by
  have hh := List.length_eq_countP_add_countP (isDD u v) (l := activeScopes S)
  simpa [ddEdges, otherSupports, ddScopes, otherScopes, activeCount, activeScopes,
    List.countP_eq_length_filter] using hh.symm

/-- All cut and coverage hypotheses are derived inside this final theorem. -/
theorem universal_table_lower_bound {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) :
    optimalCost (differing u v).length (common u v).length ≤ activeCount S := by
  have hd : (differing u v).Nodup := (List.nodup_finRange n).filter _
  have hc : (common u v).Nodup := (List.nodup_finRange n).filter _
  have hh := pairwise_table_cost_lower_bound (differing u v) (common u v) hd hc
    (ddEdges S u v) (otherSupports S u v) (dd_cut_connected S u v hexact)
    (other_support_size S u v) (common_covered S u v hexact)
  simpa [partition_cost] using hh

#print axioms dd_cut_connected
#print axioms common_covered
#print axioms universal_table_lower_bound
end ModelLowerBound
