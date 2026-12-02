import Reverse.PackingCertificates
/-!
# A shared-word obstruction for the four-bit top sentinel

Author: Dom the Developer

The routes 22 -> 190 and 26 -> 222 both have Hamming distance three.
After other required terminals are excluded, every shortest route for
either pair must use the same penultimate word 158. Consequently at least
one route needs two extra edges, lifting the aggregate lower bound to 64.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRouteScaling.FourBit

open ReverseRoutes ReverseRoutePacking

def terminal (p q : Nat) : Nat := 16*p + if q = 2 then 14 else q-1

def Family (paths : SmallRoute → List Nat) : Prop :=
  ∀ r ∈ separatedFourRoutes,
    Trace 8 (r.p*r.q) (terminal r.p r.q) (paths r) ∧
    ∀ v ∈ paths r, v < 256

def route11 : SmallRoute := separatedFourRoutes[3]
def route13 : SmallRoute := separatedFourRoutes[4]
def blocked11 : List Nat := [62,182]
def blocked13 : List Nat := [94,218]

theorem route11_mem : route11 ∈ separatedFourRoutes := by decide
theorem route13_mem : route13 ∈ separatedFourRoutes := by decide
theorem routes_different : route11 ≠ route13 := by decide

theorem endpoint_data :
    route11.p = 11 ∧ route11.q = 2 ∧ route13.p = 13 ∧ route13.q = 2 ∧
    terminal 11 2 = 190 ∧ terminal 13 2 = 222 ∧
    distance (bits 8 22) (bits 8 190) = 3 ∧
    distance (bits 8 26) (bits 8 222) = 3 := by decide

/-- Exact shortest penultimate vertices for the two colliding demands. -/
theorem shortest_predecessors :
    (∀ v : Fin 256,
      (distance (bits 8 22) (bits 8 v.val) = 2 ∧
       distance (bits 8 v.val) (bits 8 190) = 1) ↔ v.val ∈ [62,158,182]) ∧
    (∀ v : Fin 256,
      (distance (bits 8 26) (bits 8 v.val) = 2 ∧
       distance (bits 8 v.val) (bits 8 222) = 1) ↔ v.val ∈ [94,158,218]) := by
  decide

def TerminalOwned (r : SmallRoute) (v : Nat) : Prop :=
  ∃ i : Fin separatedFourRoutes.length,
    separatedFourRoutes[i] ≠ r ∧
    terminal (separatedFourRoutes[i]).p (separatedFourRoutes[i]).q = v

instance (r : SmallRoute) (v : Nat) : Decidable (TerminalOwned r v) := by
  unfold TerminalOwned
  infer_instance

/-- 62 and 182 are the required terminals of (3,2) and (11,7). -/
theorem blocked11_owners : ∀ v ∈ blocked11, TerminalOwned route11 v := by decide

/-- 94 and 218 are the required terminals of (5,2) and (13,11). -/
theorem blocked13_owners : ∀ v ∈ blocked13, TerminalOwned route13 v := by decide

theorem owned_vertices_avoided (paths : SmallRoute → List Nat) (hf : Family paths)
    (hd : DisjointFamily separatedFourRoutes paths)
    (r : SmallRoute) (hr : r ∈ separatedFourRoutes) (blocked : List Nat)
    (owners : ∀ v ∈ blocked, TerminalOwned r v) :
    ∀ v ∈ paths r, v ∉ blocked := by
  intro v hv hblocked
  obtain ⟨i, hne, hend⟩ := owners v hblocked
  have hi : separatedFourRoutes[i] ∈ separatedFourRoutes := List.getElem_mem _
  have hm := (hf _ hi).1.last_mem
  rw [hend] at hm
  exact hd r hr _ hi (Ne.symm hne) v hv hm

theorem add_avoided_common {ws blocked : List Nat}
    (ha : ∀ v ∈ ws, v ∉ blocked) (hc : 158 ∉ ws) :
    ∀ v ∈ ws, v ∉ 158 :: blocked := by
  intro v hv hmem
  rcases List.mem_cons.mp hmem with he | hm
  · subst v
    exact hc hv
  · exact ha v hv hm

theorem last_step11_away_from_common :
    ∀ v : Fin 256,
      distance (bits 8 v.val) (bits 8 190) = 1 → v.val ∉ 158 :: blocked11 →
      4 ≤ distance (bits 8 22) (bits 8 v.val) := by decide

theorem last_step13_away_from_common :
    ∀ v : Fin 256,
      distance (bits 8 v.val) (bits 8 222) = 1 → v.val ∉ 158 :: blocked13 →
      4 ≤ distance (bits 8 26) (bits 8 v.val) := by decide

theorem last_step_lower_bound {width x y k : Nat} {ws : List Nat}
    (hne : x ≠ y) (ht : Trace width x y ws)
    (hb : ∀ v ∈ ws, v < 2^width) (blocked : List Nat)
    (ha : ∀ v ∈ ws, v ∉ blocked)
    (hlast : ∀ v : Fin (2^width),
      distance (bits width v.val) (bits width y) = 1 → v.val ∉ blocked →
      k ≤ distance (bits width x) (bits width v.val)) :
    k+1 ≤ ws.length-1 := by
  rcases ht.last_decomposition with ⟨he, _⟩ | ⟨v, j, hv, he, hp, hlen⟩
  · exact False.elim (hne he)
  · have hl := hlast ⟨v, hb v hv⟩ he.distance_one (ha v hv)
    change k ≤ distance (bits width x) (bits width v) at hl
    have hj := hp.distance_le_length
    omega

theorem avoids_common11_needs_five {ws : List Nat}
    (ht : Trace 8 22 190 ws) (hb : ∀ v ∈ ws, v < 256)
    (ha : ∀ v ∈ ws, v ∉ blocked11) (hc : 158 ∉ ws) :
    5 ≤ ws.length-1 :=
  last_step_lower_bound (by decide) ht hb (158 :: blocked11)
    (add_avoided_common ha hc) last_step11_away_from_common

theorem avoids_common13_needs_five {ws : List Nat}
    (ht : Trace 8 26 222 ws) (hb : ∀ v ∈ ws, v < 256)
    (ha : ∀ v ∈ ws, v ∉ blocked13) (hc : 158 ∉ ws) :
    5 ≤ ws.length-1 :=
  last_step_lower_bound (by decide) ht hb (158 :: blocked13)
    (add_avoided_common ha hc) last_step13_away_from_common

/-- A local structural statement: either three-edge route must meet word
158 once the two other terminal predecessors are unavailable. -/
theorem shortest11_uses_common {ws : List Nat}
    (ht : Trace 8 22 190 ws) (hb : ∀ v ∈ ws, v < 256)
    (ha : ∀ v ∈ ws, v ∉ blocked11) (hlen : ws.length-1 = 3) : 158 ∈ ws := by
  by_cases hc : 158 ∈ ws
  · exact hc
  · have h := avoids_common11_needs_five ht hb ha hc
    omega

theorem shortest13_uses_common {ws : List Nat}
    (ht : Trace 8 26 222 ws) (hb : ∀ v ∈ ws, v < 256)
    (ha : ∀ v ∈ ws, v ∉ blocked13) (hlen : ws.length-1 = 3) : 158 ∈ ws := by
  by_cases hc : 158 ∈ ws
  · exact hc
  · have h := avoids_common13_needs_five ht hb ha hc
    omega

/-- At most one disjoint route can use 158. The other must detour. -/
theorem a_pair_must_detour (paths : SmallRoute → List Nat) (hf : Family paths)
    (hd : DisjointFamily separatedFourRoutes paths) :
    5 ≤ (paths route11).length-1 ∨ 5 ≤ (paths route13).length-1 := by
  have h11 := hf route11 route11_mem
  have h13 := hf route13 route13_mem
  have ht11 : Trace 8 22 190 (paths route11) := h11.1
  have ht13 : Trace 8 26 222 (paths route13) := h13.1
  have ha11 := owned_vertices_avoided paths hf hd route11 route11_mem _ blocked11_owners
  have ha13 := owned_vertices_avoided paths hf hd route13 route13_mem _ blocked13_owners
  by_cases hc : 158 ∈ paths route11
  · have hnot13 : 158 ∉ paths route13 :=
      hd route11 route11_mem route13 route13_mem routes_different 158 hc
    exact Or.inr (avoids_common13_needs_five ht13 h13.2 ha13 hnot13)
  · exact Or.inl (avoids_common11_needs_five ht11 h11.2 ha11 hc)

def hamming (r : SmallRoute) : Nat :=
  distance (bits 8 (r.p*r.q)) (bits 8 (terminal r.p r.q))

theorem hamming_sum : (separatedFourRoutes.map hamming).sum = 62 := by decide

def boostedLength (special r : SmallRoute) : Nat :=
  hamming r + if r = special then 2 else 0

theorem boosted_sum11 : (separatedFourRoutes.map (boostedLength route11)).sum = 64 := by decide
theorem boosted_sum13 : (separatedFourRoutes.map (boostedLength route13)).sum = 64 := by decide

theorem aggregate_from_boost (paths : SmallRoute → List Nat) (hf : Family paths)
    (special : SmallRoute) (hdist : hamming special = 3)
    (hlong : 5 ≤ (paths special).length-1)
    (hsum : (separatedFourRoutes.map (boostedLength special)).sum = 64) :
    64 ≤ (separatedFourRoutes.map (fun r => (paths r).length-1)).sum := by
  have hpoint : ∀ r ∈ separatedFourRoutes,
      boostedLength special r ≤ (paths r).length-1 := by
    intro r hr
    by_cases he : r = special
    · subst r
      simpa [boostedLength, hdist] using hlong
    · have hbase := (hf r hr).1.toPath.distance_le_length
      simpa [boostedLength, he, hamming] using hbase
  have ht := sum_map_le_sum_map separatedFourRoutes (boostedLength special)
    (fun r => (paths r).length-1) hpoint
  rw [hsum] at ht
  exact ht

/-- Every complete disjoint family for the four-bit top sentinel costs at
least 64 one-bit moves, two above its aggregate Hamming lower bound. -/
theorem aggregate_lower_bound (paths : SmallRoute → List Nat) (hf : Family paths)
    (hd : DisjointFamily separatedFourRoutes paths) :
    64 ≤ (separatedFourRoutes.map (fun r => (paths r).length-1)).sum := by
  rcases a_pair_must_detour paths hf hd with h11 | h13
  · exact aggregate_from_boost paths hf route11 (by decide) h11 boosted_sum11
  · exact aggregate_from_boost paths hf route13 (by decide) h13 boosted_sum13

/-- Structural explanation of the archived shortest-packing UNSAT result. -/
theorem all_shortest_disjoint_impossible (paths : SmallRoute → List Nat)
    (hf : Family paths) (hd : DisjointFamily separatedFourRoutes paths) :
    ¬ (∀ r ∈ separatedFourRoutes, (paths r).length-1 = hamming r) := by
  intro hs
  have hlow := aggregate_lower_bound paths hf hd
  have hu := sum_map_le_sum_map separatedFourRoutes
    (fun r => (paths r).length-1) hamming (fun r hr => Nat.le_of_eq (hs r hr))
  rw [hamming_sum] at hu
  omega

end ReverseRouteScaling.FourBit
