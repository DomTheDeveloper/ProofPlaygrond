import Reverse.PackingCertificates
/-!
# Lower bounds for all six admissible five-bit constant sentinels

Author: Dom the Developer

Two forced detours at c=14 lift its Hamming sum 314 to 318. Every other
admissible constant has Hamming sum at least 318. This file proves the
lower bound for the whole six-constant class, independently of a solver.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking.Sentinel

open ReverseRoutes

def endpoint (c p q : Nat) : Nat := 32*p + if q = 2 then c else q-1
def admissibleConstants : List Nat := [0,8,14,20,24,26]

/-- Exactly the in-range even codes unused by an odd prime below 32. -/
theorem admissible_classification :
    ∀ c : Fin 32, (c.val % 2 = 0 ∧ ¬ TrialPrime (c.val+1)) ↔
      c.val ∈ admissibleConstants := by decide

def FamilyWalks (c : Nat) (paths : SmallRoute → List Nat) : Prop :=
  ∀ r ∈ separatedFiveRoutes,
    Trace 10 (r.p*r.q) (endpoint c r.p r.q) (paths r) ∧
    ∀ v ∈ paths r, v < 1024

def hammingSum (c : Nat) : Nat :=
  (separatedFiveRoutes.map (fun r =>
    distance (bits 10 (r.p*r.q)) (bits 10 (endpoint c r.p r.q)))).sum

theorem hamming_sum_table :
    admissibleConstants.map hammingSum = [328,326,314,328,328,318] := by decide

theorem hamming_sum_nonfourteen :
    ∀ c ∈ admissibleConstants, c ≠ 14 → 318 ≤ hammingSum c := by decide

theorem aggregate_hamming_bound {c : Nat} {paths : SmallRoute → List Nat}
    (h : FamilyWalks c paths) :
    hammingSum c ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  apply sum_map_le_sum_map
  intro r hr
  exact (h r hr).1.toPath.distance_le_length

def route17 : SmallRoute := separatedFiveRoutes[5]
def route19 : SmallRoute := separatedFiveRoutes[6]
def forbidden17 : List Nat := [554,550,46]
def forbidden19 : List Nat := [614,558,110]

theorem route17_mem : route17 ∈ separatedFiveRoutes := by decide
theorem route19_mem : route19 ∈ separatedFiveRoutes := by decide

theorem route17_unique :
    ∀ r ∈ separatedFiveRoutes, r.p = 17 ∧ r.q = 2 → r = route17 := by decide

theorem route19_unique :
    ∀ r ∈ separatedFiveRoutes, r.p = 19 ∧ r.q = 2 → r = route19 := by decide

/-- Owners may be roots or terminals. The word 46 is the root 23*2. -/
def OwnedElsewhere (c : Nat) (r : SmallRoute) (v : Nat) : Prop :=
  ∃ i : Fin separatedFiveRoutes.length,
    separatedFiveRoutes[i] ≠ r ∧
      (v = (separatedFiveRoutes[i]).p * (separatedFiveRoutes[i]).q ∨
       v = endpoint c (separatedFiveRoutes[i]).p (separatedFiveRoutes[i]).q)

instance (c : Nat) (r : SmallRoute) (v : Nat) : Decidable (OwnedElsewhere c r v) := by
  unfold OwnedElsewhere
  infer_instance

theorem forbidden17_owners : ∀ v ∈ forbidden17, OwnedElsewhere 14 route17 v := by decide
theorem forbidden19_owners : ∀ v ∈ forbidden19, OwnedElsewhere 14 route19 v := by decide

theorem last_step17 :
    ∀ v : Fin 1024,
      distance (bits 10 v.val) (bits 10 558) = 1 → v.val ∉ forbidden17 →
      4 ≤ distance (bits 10 34) (bits 10 v.val) := by decide

theorem last_step19 :
    ∀ v : Fin 1024,
      distance (bits 10 v.val) (bits 10 622) = 1 → v.val ∉ forbidden19 →
      4 ≤ distance (bits 10 38) (bits 10 v.val) := by decide

theorem avoid_owned_vertices {c : Nat} (paths : SmallRoute → List Nat)
    (hw : FamilyWalks c paths)
    (hd : DisjointFamily separatedFiveRoutes paths)
    (r : SmallRoute) (hr : r ∈ separatedFiveRoutes)
    (forbidden : List Nat)
    (owners : ∀ v ∈ forbidden, OwnedElsewhere c r v) :
    ∀ v ∈ paths r, v ∉ forbidden := by
  intro v hv hf
  obtain ⟨i, hne, heq⟩ := owners v hf
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hs := (hw _ hi).1
  have hm : v ∈ paths separatedFiveRoutes[i] := by
    rcases heq with hroot | hend
    · rw [hroot]
      exact hs.head_mem
    · rw [hend]
      exact hs.last_mem
  exact hd r hr _ hi (Ne.symm hne) v hv hm

theorem last_step_lower_bound {x y k : Nat} {ws : List Nat}
    (hne : x ≠ y) (hw : Trace 10 x y ws)
    (hb : ∀ v ∈ ws, v < 1024) (forbidden : List Nat)
    (ha : ∀ v ∈ ws, v ∉ forbidden)
    (hlast : ∀ v : Fin 1024,
      distance (bits 10 v.val) (bits 10 y) = 1 → v.val ∉ forbidden →
      k ≤ distance (bits 10 x) (bits 10 v.val)) :
    k+1 ≤ ws.length-1 := by
  rcases hw.last_decomposition with ⟨he, _⟩ | ⟨v, j, hv, he, hp, hlen⟩
  · exact False.elim (hne he)
  · have hl := hlast ⟨v, hb v hv⟩ he.distance_one (ha v hv)
    change k ≤ distance (bits 10 x) (bits 10 v) at hl
    have hj := hp.distance_le_length
    omega

theorem route17_needs_five (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 14 paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    5 ≤ (paths route17).length-1 := by
  have h := hw route17 route17_mem
  have ht : Trace 10 34 558 (paths route17) := h.1
  exact last_step_lower_bound (by decide) ht h.2 forbidden17
    (avoid_owned_vertices paths hw hd route17 route17_mem _ forbidden17_owners) last_step17

theorem route19_needs_five (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 14 paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    5 ≤ (paths route19).length-1 := by
  have h := hw route19 route19_mem
  have ht : Trace 10 38 622 (paths route19) := h.1
  exact last_step_lower_bound (by decide) ht h.2 forbidden19
    (avoid_owned_vertices paths hw hd route19 route19_mem _ forbidden19_owners) last_step19

def requiredLength14 (r : SmallRoute) : Nat :=
  distance (bits 10 (r.p*r.q)) (bits 10 (endpoint 14 r.p r.q)) +
    if (r.p = 17 ∧ r.q = 2) ∨ (r.p = 19 ∧ r.q = 2) then 2 else 0

theorem required_length14_sum :
    (separatedFiveRoutes.map requiredLength14).sum = 318 := by decide

theorem fourteen_aggregate_lower_bound (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 14 paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  have h17 := route17_needs_five paths hw hd
  have h19 := route19_needs_five paths hw hd
  have hpoint : ∀ r ∈ separatedFiveRoutes,
      requiredLength14 r ≤ (paths r).length-1 := by
    intro r hr
    by_cases h17r : r.p = 17 ∧ r.q = 2
    · have heq := route17_unique r hr h17r
      subst r
      change 5 ≤ (paths route17).length-1
      exact h17
    · by_cases h19r : r.p = 19 ∧ r.q = 2
      · have heq := route19_unique r hr h19r
        subst r
        change 5 ≤ (paths route19).length-1
        exact h19
      · have hh := (hw r hr).1.toPath.distance_le_length
        simpa [requiredLength14, h17r, h19r] using hh
  have hsum := sum_map_le_sum_map separatedFiveRoutes requiredLength14
    (fun r => (paths r).length-1) hpoint
  rw [required_length14_sum] at hsum
  exact hsum

/-- Uniform lower bound across the entire six-constant encoding class. -/
theorem six_sentinel_aggregate_lower_bound (c : Nat) (hc : c ∈ admissibleConstants)
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks c paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  by_cases h14 : c = 14
  · subst c
    exact fourteen_aggregate_lower_bound paths hw hd
  · exact Nat.le_trans (hamming_sum_nonfourteen c hc h14) (aggregate_hamming_bound hw)

theorem admissible_sentinel_aggregate_lower_bound (c : Fin 32)
    (hc : c.val % 2 = 0 ∧ ¬ TrialPrime (c.val+1))
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks c.val paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum :=
  six_sentinel_aggregate_lower_bound c.val ((admissible_classification c).mp hc) paths hw hd

end ReverseRoutePacking.Sentinel
