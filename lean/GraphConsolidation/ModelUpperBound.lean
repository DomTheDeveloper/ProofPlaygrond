import GraphConsolidation.ExhaustiveModel
import GraphConsolidation.GeneralOptimality
import GraphConsolidation.ModelLowerBound
/-!
# Matching construction for the minimum active-table count
Byline: Dom the Developer

A star couples the differing coordinates. Pairs of common coordinates are
pinned by singleton binary tables, with one unary pin for an odd remainder.
The final theorem combines this construction with the universal lower bound.
-/

namespace ModelUpperBound
open ExhaustiveModel GeneralOptimality ModelLowerBound

/-- Orient a binary scope canonically. Repeated endpoints reduce to a unary. -/
def pairScope {n : Nat} (i j : Fin n) : Scope n :=
  if h : i.val < j.val then .binary ⟨i, j, h⟩
  else if h : j.val < i.val then .binary ⟨j, i, h⟩
  else .unary i

theorem pairScope_projection_iff {n : Nat} (u v x : Word n) (i j : Fin n) :
    acceptsAt (projection u v) (pairScope i j) x = true ↔
      (x i = u i ∧ x j = u j) ∨ (x i = v i ∧ x j = v j) := by
  unfold pairScope
  split
  · simp [acceptsAt, rowAt, projection]
  · split
    · simp [acceptsAt, rowAt, projection, and_comm]
    · have he : i = j := Fin.ext (by omega)
      subst j
      simp [acceptsAt, rowAt, projection]

def pairedScopes {n : Nat} : List (Fin n) → List (Scope n)
  | [] => []
  | [i] => [.unary i]
  | i :: j :: rest => pairScope i j :: pairedScopes rest

theorem pairedScopes_length {n : Nat} (indices : List (Fin n)) :
    (pairedScopes indices).length = (indices.length + 1) / 2 := by
  cases indices with
  | nil => simp [pairedScopes]
  | cons i tail =>
    cases tail with
    | nil => simp [pairedScopes]
    | cons j rest =>
      have ih := pairedScopes_length rest
      simp only [pairedScopes, List.length_cons, ih]
      omega
termination_by indices.length

theorem pairedScopes_pin_common {n : Nat} (u v x : Word n) (indices : List (Fin n))
    (hcommon : ∀ i ∈ indices, u i = v i)
    (haccept : ∀ s ∈ pairedScopes indices, acceptsAt (projection u v) s x = true) :
    ∀ i ∈ indices, x i = u i := by
  cases indices with
  | nil => simp
  | cons i tail =>
    cases tail with
    | nil =>
      have hi := haccept (.unary i) (by simp [pairedScopes])
      have hc := hcommon i (by simp)
      have hxi : x i = u i := by
        simpa [acceptsAt, rowAt, projection, ← hc] using hi
      intro j hj
      have he : j = i := by simpa using hj
      simpa [he] using hxi
    | cons j rest =>
      have hij := (pairScope_projection_iff u v x i j).1
        (haccept (pairScope i j) (by simp [pairedScopes]))
      have hci := hcommon i (by simp)
      have hcj := hcommon j (by simp)
      have hxi : x i = u i := by rcases hij with hh | hh <;> simp_all
      have hxj : x j = u j := by rcases hij with hh | hh <;> simp_all
      have ih := pairedScopes_pin_common u v x rest
        (by intro k hk; exact hcommon k (by simp [hk]))
        (by intro s hs; exact haccept s (by simp [pairedScopes, hs]))
      intro k hk
      rcases List.mem_cons.mp hk with he | hk
      · simpa [he] using hxi
      · rcases List.mem_cons.mp hk with he | hk
        · simpa [he] using hxj
        · exact ih k hk
termination_by indices.length

def listSystem {n : Nat} (u v : Word n) (scopes : List (Scope n)) : System n :=
  fromSupport u v (fun s => decide (s ∈ scopes))

theorem listSystem_on_list {n : Nat} (u v x : Word n) (scopes : List (Scope n))
    (hs : Satisfies (listSystem u v scopes) x) :
    ∀ s ∈ scopes, acceptsAt (projection u v) s x = true := by
  intro s hm
  have hh := hs s
  change acceptsAt (fromSupport u v (fun t => decide (t ∈ scopes))) s x = true at hh
  rw [accepts_from_support] at hh
  simpa [hm] using hh

theorem listSystem_cost_le {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    activeCount (listSystem u v scopes) ≤ scopes.length := by
  have hd : ((allScopes n).filter (activeAt (listSystem u v scopes))).Nodup :=
    (all_scopes_nodup n).filter _
  have hsub : (allScopes n).filter (activeAt (listSystem u v scopes)) ⊆ scopes := by
    intro s hs
    have ha := (List.mem_filter.mp hs).2
    by_cases hm : s ∈ scopes
    · exact hm
    · cases s <;> simp [listSystem, activeAt, fromSupport, atomScope, hm] at ha
  have hh := hd.length_le_of_subset hsub
  simpa [activeCount, List.countP_eq_length_filter] using hh

/-- A star on a nonempty differing list plus paired common pins is exact. -/
theorem star_pairing_exact {n : Nat} (u v : Word n) (pivot : Fin n)
    (rest : List (Fin n)) (hlist : differing u v = pivot :: rest) :
    ExactSolutions (listSystem u v
      (rest.map (pairScope pivot) ++ pairedScopes (common u v))) u v := by
  let scopes := rest.map (pairScope pivot) ++ pairedScopes (common u v)
  have hpivot : u pivot ≠ v pivot := by
    have hm : pivot ∈ differing u v := by rw [hlist]; simp
    simpa using (List.mem_filter.mp hm).2
  intro x
  constructor
  · intro hx
    have hs := listSystem_on_list u v x scopes hx
    have hcommon : ∀ i ∈ common u v, x i = u i := by
      apply pairedScopes_pin_common u v x (common u v)
      · intro i hi
        simpa using (List.mem_filter.mp hi).2
      · intro s hmem
        exact hs s (List.mem_append_right _ hmem)
    have hstar : ∀ i ∈ rest,
        (x pivot = u pivot ∧ x i = u i) ∨ (x pivot = v pivot ∧ x i = v i) := by
      intro i hi
      exact (pairScope_projection_iff u v x pivot i).1
        (hs (pairScope pivot i) (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))
    by_cases hxroot : x pivot = u pivot
    · apply Or.inl
      funext i
      by_cases hci : u i = v i
      · exact hcommon i (List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩)
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩
        rw [hlist] at hm
        rcases List.mem_cons.mp hm with he | hi
        · simpa [he] using hxroot
        · rcases hstar i hi with hh | hh
          · exact hh.2
          · exact False.elim (hpivot (hxroot.symm.trans hh.1))
    · have hxrootv : x pivot = v pivot := by
        cases ha : x pivot <;> cases hb : u pivot <;> cases hc : v pivot <;> simp_all
      apply Or.inr
      funext i
      by_cases hci : u i = v i
      · exact (hcommon i (List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩)).trans hci
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩
        rw [hlist] at hm
        rcases List.mem_cons.mp hm with he | hi
        · simpa [he] using hxrootv
        · rcases hstar i hi with hh | hh
          · exact False.elim (hxroot hh.1)
          · exact hh.2
  · intro hx
    have ht := support_preserves_targets u v (fun s => decide (s ∈ scopes))
    rcases hx with rfl | rfl
    · exact ht.1
    · exact ht.2

/-- A fully explicit finite table system attains the all-width lower bound. -/
theorem exists_optimal_system {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length := by
  cases hlist : differing u v with
  | nil =>
    apply False.elim
    apply hne
    funext i
    by_cases hi : u i = v i
    · exact hi
    · have hm : i ∈ differing u v :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hi⟩
      simp [hlist] at hm
  | cons pivot rest =>
    let scopes := rest.map (pairScope pivot) ++ pairedScopes (common u v)
    let S := listSystem u v scopes
    have hexact : ExactSolutions S u v := star_pairing_exact u v pivot rest hlist
    have hupper := listSystem_cost_le u v scopes
    have hlength : scopes.length = optimalCost (differing u v).length (common u v).length := by
      simp [scopes, optimalCost, hlist, pairedScopes_length]
    have hlower := universal_table_lower_bound S u v hexact
    refine ⟨S, hexact, ?_⟩
    apply Nat.le_antisymm
    · simpa [S, hlength, hlist] using hupper
    · simpa [hlist] using hlower

/-- Exact minimum, attained by a system and bounded below for every system. -/
theorem exact_minimum_active_tables {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_optimal_system u v hne
  refine ⟨S, hs, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

/-- Pairing all coordinates pins one prescribed word with ceil(n/2) tables. -/
theorem singleton_pairing_exact {n : Nat} (u : Word n) :
    ExactSolutions (listSystem u u (pairedScopes (List.finRange n))) u u := by
  intro x
  constructor
  · intro hx
    have hs := listSystem_on_list u u x (pairedScopes (List.finRange n)) hx
    have hpins := pairedScopes_pin_common u u x (List.finRange n)
      (by intro i hi; rfl) hs
    exact Or.inl (funext (fun i => hpins i (List.mem_finRange i)))
  · intro hx
    have ht := support_preserves_targets u u
      (fun s => decide (s ∈ pairedScopes (List.finRange n)))
    rcases hx with he | he
    · rw [he]; exact ht.1
    · rw [he]; exact ht.1

theorem exists_singleton_optimal_system {n : Nat} (u : Word n) :
    ∃ S : System n, ExactSolutions S u u ∧ activeCount S = (n + 1) / 2 := by
  let S := listSystem u u (pairedScopes (List.finRange n))
  have hexact : ExactSolutions S u u := singleton_pairing_exact u
  have hupper : activeCount S ≤ (n + 1) / 2 := by
    simpa [pairedScopes_length] using listSystem_cost_le u u (pairedScopes (List.finRange n))
  have hlower : (n + 1) / 2 ≤ activeCount S := by
    simpa [optimalCost] using universal_table_lower_bound S u u hexact
  exact ⟨S, hexact, Nat.le_antisymm hupper hlower⟩

/-- Nat subtraction makes optimalCost 0 c = ceil(c/2), handling equal targets. -/
theorem exists_optimal_system_including_equal {n : Nat} (u v : Word n) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length := by
  by_cases he : u = v
  · subst v
    obtain ⟨S, hs, hcost⟩ := exists_singleton_optimal_system u
    exact ⟨S, hs, by simpa [optimalCost] using hcost⟩
  · exact exists_optimal_system u v he

theorem exact_minimum_including_equal {n : Nat} (u v : Word n) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_optimal_system_including_equal u v
  refine ⟨S, hs, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

/-- A single required word has exact minimum ceil(n/2), including width zero. -/
theorem singleton_minimum {n : Nat} (u : Word n) :
    ∃ S : System n, (∀ x : Word n, Satisfies S x ↔ x = u) ∧
      activeCount S = (n + 1) / 2 ∧
      ∀ T : System n, (∀ x : Word n, Satisfies T x ↔ x = u) →
        activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_singleton_optimal_system u
  refine ⟨S, ?_, hcost, ?_⟩
  · intro x
    simpa using hs x
  · intro T ht
    have htexact : ExactSolutions T u u := by intro x; simpa using ht x
    have hlower := universal_table_lower_bound T u u htexact
    rw [hcost]
    simpa [optimalCost] using hlower

/-- Width-only form: common coordinates are precisely the complement of D. -/
theorem exact_minimum_by_width {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = (differing u v).length - 1 +
        (n - (differing u v).length + 1) / 2 ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  simpa [optimalCost, common_length_eq_width_sub_differing] using
    exact_minimum_active_tables u v hne

#print axioms star_pairing_exact
#print axioms exists_optimal_system
#print axioms exact_minimum_active_tables
#print axioms singleton_minimum
#print axioms exact_minimum_by_width
end ModelUpperBound
