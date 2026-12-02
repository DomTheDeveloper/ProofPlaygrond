import Reverse.PackingCertificates
/-!
# Exact aggregate optimum for the separated five-bit family

Author: Dom the Developer

The product 38 has terminal 608. Its four Hamming-decreasing terminal
predecessors are terminals for other required pairs. A disjoint family
must therefore give this pair at least six edges, rather than four.
The exhibited family attains the resulting lower bound of 330 edges.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking

open ReverseRoutes

def blockedRoute : SmallRoute := separatedFiveRoutes[6]

def forbiddenTerminals : List Nat := [96,544,610,612]

theorem blockedRoute_mem : blockedRoute ∈ separatedFiveRoutes := by decide

theorem blockedRoute_endpoints :
    blockedRoute.p = 19 ∧ blockedRoute.q = 2 ∧
    blockedRoute.p * blockedRoute.q = 38 ∧
    endpoint 5 true blockedRoute.p blockedRoute.q = 608 := by decide

theorem blockedRoute_unique :
    ∀ r ∈ separatedFiveRoutes, r.p = 19 ∧ r.q = 2 → r = blockedRoute := by
  decide

/-- Each forbidden word belongs to a different required terminal. -/
theorem forbidden_terminal_owners :
    ∀ v ∈ forbiddenTerminals, ∃ i : Fin separatedFiveRoutes.length,
      separatedFiveRoutes[i] ≠ blockedRoute ∧
      endpoint 5 true (separatedFiveRoutes[i]).p (separatedFiveRoutes[i]).q = v := by
  decide

theorem blocked_shortest_predecessors :
    ∀ v : Fin 1024,
      (distance (bits 10 38) (bits 10 v.val) = 3 ∧
        distance (bits 10 v.val) (bits 10 608) = 1) ↔
      v.val ∈ forbiddenTerminals := by
  decide

/-- Finite last-edge certificate: every permitted predecessor of 608
is at least five edges away from 38 in the ten-dimensional cube. -/
theorem allowed_last_step_distance :
    ∀ v : Fin 1024,
      distance (bits 10 v.val) (bits 10 608) = 1 →
      v.val ∉ forbiddenTerminals →
      5 ≤ distance (bits 10 38) (bits 10 v.val) := by
  decide

theorem blocked_walk_needs_six {ws : List Nat}
    (hw : Trace 10 38 608 ws)
    (hb : ∀ v ∈ ws, v < 1024)
    (ha : ∀ v ∈ ws, v ∉ forbiddenTerminals) : 6 ≤ ws.length - 1 := by
  rcases hw.last_decomposition with ⟨he, _⟩ | ⟨v, k, hv, he, hp, hlen⟩
  · omega
  · have hl := allowed_last_step_distance ⟨v, hb v hv⟩ he.distance_one (ha v hv)
    change 5 ≤ distance (bits 10 38) (bits 10 v) at hl
    have hk := hp.distance_le_length
    omega

theorem disjoint_family_avoids_forbidden
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 5 true separatedFiveRoutes paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    ∀ v ∈ paths blockedRoute, v ∉ forbiddenTerminals := by
  intro v hv hforbidden
  obtain ⟨i, hne, hend⟩ := forbidden_terminal_owners v hforbidden
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hm := (hw _ hi).1.last_mem
  rw [hend] at hm
  exact hd blockedRoute blockedRoute_mem _ hi (Ne.symm hne) v hv hm

theorem disjoint_family_blocked_length
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 5 true separatedFiveRoutes paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    6 ≤ (paths blockedRoute).length - 1 := by
  have hb := hw blockedRoute blockedRoute_mem
  have htrace : Trace 10 38 608 (paths blockedRoute) := hb.1
  exact blocked_walk_needs_six htrace hb.2
    (disjoint_family_avoids_forbidden paths hw hd)

/-- No globally disjoint family can make every route individually shortest. -/
theorem separatedFive_all_shortest_impossible
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 5 true separatedFiveRoutes paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    ¬ (∀ r ∈ separatedFiveRoutes,
      (paths r).length - 1 = distance (bits 10 (r.p*r.q))
        (bits 10 (endpoint 5 true r.p r.q))) := by
  intro hs
  have hlong := disjoint_family_blocked_length paths hw hd
  have hshort := hs blockedRoute blockedRoute_mem
  change (paths blockedRoute).length - 1 = 4 at hshort
  omega

def requiredLength (r : SmallRoute) : Nat :=
  distance (bits 10 (r.p*r.q)) (bits 10 (endpoint 5 true r.p r.q)) +
    if r.p = 19 ∧ r.q = 2 then 2 else 0

theorem required_length_sum :
    (separatedFiveRoutes.map requiredLength).sum = 330 := by decide

/-- Exact lower bound for arbitrary disjoint, ten-bit one-edge-per-step
walks between all 55 required endpoint pairs. This is a graph metric,
not a reversible-circuit gate count. -/
theorem separatedFive_aggregate_optimal
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 5 true separatedFiveRoutes paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    330 ≤ (separatedFiveRoutes.map (fun r => (paths r).length - 1)).sum := by
  have hlong := disjoint_family_blocked_length paths hw hd
  have hpoint : ∀ r ∈ separatedFiveRoutes,
      requiredLength r ≤ (paths r).length - 1 := by
    intro r hr
    by_cases hs : r.p = 19 ∧ r.q = 2
    · have heq := blockedRoute_unique r hr hs
      subst r
      change 6 ≤ (paths blockedRoute).length - 1
      exact hlong
    · have hh := (hw r hr).1.toPath.distance_le_length
      simpa [requiredLength, hs] using hh
  have hsum := sum_map_le_sum_map separatedFiveRoutes requiredLength
    (fun r => (paths r).length - 1) hpoint
  rw [required_length_sum] at hsum
  exact hsum

/-- The displayed disjoint family attains the proved aggregate optimum. -/
theorem separatedFive_exact_optimum :
    FamilyWalks 5 true separatedFiveRoutes SmallRoute.words ∧
    DisjointFamily separatedFiveRoutes SmallRoute.words ∧
    (separatedFiveRoutes.map (fun r => r.words.length - 1)).sum = 330 ∧
    ∀ paths : SmallRoute → List Nat,
      FamilyWalks 5 true separatedFiveRoutes paths →
      DisjointFamily separatedFiveRoutes paths →
      330 ≤ (separatedFiveRoutes.map (fun r => (paths r).length - 1)).sum := by
  exact ⟨separatedFive_genuine_walks, separatedFive_pairwise_disjoint,
    separatedFive_statistics.2.1, separatedFive_aggregate_optimal⟩

end ReverseRoutePacking
