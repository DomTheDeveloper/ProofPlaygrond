import Reverse.FourBitTopObstruction
import Reverse.TopSentinel
/-!
# An exact 64-edge remedy for the four-bit shared-word obstruction

Author: Dom the Developer

This finite current-word decoder detours only the pair (11,2), by two edges.
Every other route is shortest. The structural lower bound proves optimality.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRouteScaling.FourBit

open ReverseRoutes ReverseRoutePacking

def remedyPaths (r : SmallRoute) : List Nat :=
  match r.p, r.q with
  | 3, 2 => [6,38,46,62]
  | 5, 2 => [10,74,90,94]
  | 7, 2 => [14,78,110,126]
  | 11, 2 => [22,23,31,63,191,190]
  | 13, 2 => [26,30,158,222]
  | 5, 3 => [15,79,71,67,66,82]
  | 7, 3 => [21,17,16,48,112,114]
  | 11, 3 => [33,32,34,50,178]
  | 13, 3 => [39,7,3,2,18,146,210]
  | 7, 5 => [35,99,98,96,100,116]
  | 11, 5 => [55,53,181,180]
  | 13, 5 => [65,64,68,84,212]
  | 11, 7 => [77,13,5,4,20,52,54,182]
  | 13, 7 => [91,83,87,86,214]
  | 13, 11 => [143,139,138,154,218]
  | _, _ => []

def remedyNext : Nat → Nat
  | 6 => 38
  | 38 => 46
  | 46 => 62
  | 10 => 74
  | 74 => 90
  | 90 => 94
  | 14 => 78
  | 78 => 110
  | 110 => 126
  | 22 => 23
  | 23 => 31
  | 31 => 63
  | 63 => 191
  | 191 => 190
  | 26 => 30
  | 30 => 158
  | 158 => 222
  | 15 => 79
  | 79 => 71
  | 71 => 67
  | 67 => 66
  | 66 => 82
  | 21 => 17
  | 17 => 16
  | 16 => 48
  | 48 => 112
  | 112 => 114
  | 33 => 32
  | 32 => 34
  | 34 => 50
  | 50 => 178
  | 39 => 7
  | 7 => 3
  | 3 => 2
  | 2 => 18
  | 18 => 146
  | 146 => 210
  | 35 => 99
  | 99 => 98
  | 98 => 96
  | 96 => 100
  | 100 => 116
  | 55 => 53
  | 53 => 181
  | 181 => 180
  | 65 => 64
  | 64 => 68
  | 68 => 84
  | 84 => 212
  | 77 => 13
  | 13 => 5
  | 5 => 4
  | 4 => 20
  | 20 => 52
  | 52 => 54
  | 54 => 182
  | 91 => 83
  | 83 => 87
  | 87 => 86
  | 86 => 214
  | 143 => 139
  | 139 => 138
  | 138 => 154
  | 154 => 218
  | w => w

def RemedyValid (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 16 ∧
  (remedyPaths r).head? = some (r.p*r.q) ∧
  (remedyPaths r).getLast? = some (terminal r.p r.q) ∧
  (∀ w ∈ remedyPaths r, w < 256) ∧
  ReverseRoutePacking.oneBitSteps 8 (remedyPaths r) = true ∧
  followsNext remedyNext (remedyPaths r) = true

instance (r : SmallRoute) : Decidable (RemedyValid r) := by
  unfold RemedyValid
  infer_instance

theorem remedy_verified : ∀ r ∈ separatedFourRoutes, RemedyValid r := by decide

theorem remedy_vertices_disjoint :
    (separatedFourRoutes.flatMap remedyPaths).Nodup := by decide

theorem remedy_disjoint : DisjointFamily separatedFourRoutes remedyPaths :=
  disjoint_of_flatMap_nodup _ _ remedy_vertices_disjoint

theorem remedy_family : Family remedyPaths := by
  intro r hr
  obtain ⟨_, _, _, _, hh, hl, hb, he, _⟩ := remedy_verified r hr
  exact ⟨trace_of_checked_steps _ _ _ _ hh hl he, hb⟩

theorem remedy_lengths :
    ∀ r ∈ separatedFourRoutes, (remedyPaths r).length-1 =
      hamming r + (if r.p = 11 ∧ r.q = 2 then 2 else 0) := by decide

theorem remedy_statistics :
    separatedFourRoutes.length = 15 ∧
    (separatedFourRoutes.map (fun r => (remedyPaths r).length-1)).sum = 64 ∧
    separatedFourRoutes.foldl (fun k r => max k ((remedyPaths r).length-1)) 0 = 7 ∧
    (separatedFourRoutes.flatMap remedyPaths).length = 79 := by decide

theorem remedy_router_verified :
    ∀ r ∈ separatedFourRoutes,
      iterate remedyNext ((remedyPaths r).length-1) (r.p*r.q) = terminal r.p r.q ∧
      remedyNext (terminal r.p r.q) = terminal r.p r.q := by decide

theorem remedy_seven_steps :
    ∀ r ∈ separatedFourRoutes,
      iterate remedyNext 7 (r.p*r.q) = terminal r.p r.q := by decide

theorem remedy_preserves_width : ∀ w : Fin 256, remedyNext w.val < 256 := by decide

theorem remedy_step_sound :
    ∀ w : Fin 256, remedyNext w.val = w.val ∨
      distance (bits 8 w.val) (bits 8 (remedyNext w.val)) = 1 := by decide

/-- Completeness for every distinct ordered pair of primes below 16. -/
theorem remedy_decoder_complete (p q : Fin 16)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    Converges remedyNext (p.val*q.val) (ReverseSentinel.packed 16 14 p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFour_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFourRoutes[i] ∈ separatedFourRoutes := List.getElem_mem _
  have hr := remedy_router_verified _ hi
  rw [hip, hiq] at hr
  exact ⟨(remedyPaths separatedFourRoutes[i]).length-1, hr⟩

theorem remedy_decoder_seven_steps (p q : Fin 16)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    iterate remedyNext 7 (p.val*q.val) = ReverseSentinel.packed 16 14 p.val q.val := by
  obtain ⟨i, hip, hiq⟩ := separatedFour_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFourRoutes[i] ∈ separatedFourRoutes := List.getElem_mem _
  have hr := remedy_seven_steps _ hi
  rw [hip, hiq] at hr
  exact hr

def recover (N : Nat) : Nat × Nat :=
  let z := iterate remedyNext 7 N
  (z/16, ReverseSentinel.decode 14 (z%16))

theorem remedy_recovers_both_factors (p q : Fin 16)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) : recover (p.val*q.val) = (p.val,q.val) := by
  have hr := remedy_decoder_seven_steps p q hp hq hqp
  have hu := ReverseRoutePacking.TopSentinel.top_unpack 16 p.val q.val
    (by decide) (by have := hq.1; omega) hqp p.isLt
  simp only [recover, hr]
  exact Prod.ext hu.1 hu.2

/-- The extra two edges are necessary and sufficient for this encoding. -/
theorem exact_aggregate_optimum :
    Family remedyPaths ∧ DisjointFamily separatedFourRoutes remedyPaths ∧
    (separatedFourRoutes.map (fun r => (remedyPaths r).length-1)).sum = 64 ∧
    ∀ paths : SmallRoute → List Nat,
      Family paths → DisjointFamily separatedFourRoutes paths →
      64 ≤ (separatedFourRoutes.map (fun r => (paths r).length-1)).sum := by
  exact ⟨remedy_family, remedy_disjoint, remedy_statistics.2.1, aggregate_lower_bound⟩

end ReverseRouteScaling.FourBit
