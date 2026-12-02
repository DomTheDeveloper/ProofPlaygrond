#!/usr/bin/env python3
"""Generate the c=26 witness certificate, using the parent-discovered table."""
import json
from pathlib import Path

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-followup/packing"
source=HERE.parent/'alternative_results/n5_sentinel26/result.json'
data=json.loads(source.read_text())
data['sentinel']=26
(HERE/'sentinel_26.json').write_text(json.dumps(data,indent=2)+'\n')
rows=[]
steps=[]
for r in data['routes']:
    rows.append(f"  | {r['p']}, {r['q']} => ["+','.join(map(str,r['words']))+']')
    steps.extend(f'  | {a} => {b}' for a,b in zip(r['words'],r['words'][1:]))
text='''import SentinelLowerBounds
import SentinelEncoding

/-!
# A complete 318-edge five-bit decoder and six-sentinel class optimum

Author: Dom the Developer

This explicit finite table has no runtime input except the current word.
Its construction does not establish uniform all-width efficient synthesis.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking.Sentinel

open ReverseRoutes

/-- Bridge the finite trial predicate to the ordinary divisor definition. -/
theorem trial_to_prime (p : Nat) (hp : TrialPrime p) : BitRouteCore.IsPrime p := by
  refine ⟨by have := hp.1; omega, ?_⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases he : d = p
  · exact Or.inr he
  have hpos : 0 < p := by have := hp.1; omega
  have hdp := Nat.le_of_dvd hpos hd
  have hdpos := Nat.pos_of_dvd_of_pos hd hpos
  have hsmall : d < p := by omega
  have htrial := hp.2 ⟨d, hsmall⟩ (show 2 ≤ d from by omega)
  exact False.elim (htrial (Nat.mod_eq_zero_of_dvd hd))

theorem admissible_prime_classification (c : Fin 32) :
    (c.val % 2 = 0 ∧ ¬ BitRouteCore.IsPrime (c.val+1)) ↔
      c.val ∈ admissibleConstants := by
  constructor
  · intro ⟨he, hn⟩
    exact (admissible_classification c).mp ⟨he, fun ht => hn (trial_to_prime _ ht)⟩
  · intro hc
    obtain ⟨he, hn⟩ := (admissible_classification c).mpr hc
    exact ⟨he, fun hp => hn (ReverseSentinel.prime_to_trial _ hp)⟩

def paths26 (r : SmallRoute) : List Nat :=
  match r.p, r.q with
'''+ '\n'.join(rows)+'''
  | _, _ => []

/-- One current-word transition; all unlisted words are fixed. -/
def next26 : Nat → Nat
'''+ '\n'.join(steps)+'''
  | w => w

def Valid26 (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 32 ∧
  (paths26 r).head? = some (r.p*r.q) ∧
  (paths26 r).getLast? = some (endpoint 26 r.p r.q) ∧
  (∀ w ∈ paths26 r, w < 1024) ∧
  ReverseRoutePacking.oneBitSteps 10 (paths26 r) = true ∧
  followsNext next26 (paths26 r) = true

instance (r : SmallRoute) : Decidable (Valid26 r) := by
  unfold Valid26
  infer_instance

theorem paths26_verified : ∀ r ∈ separatedFiveRoutes, Valid26 r := by decide

theorem vertices26_disjoint : (separatedFiveRoutes.flatMap paths26).Nodup := by decide

theorem pairwise26_disjoint : DisjointFamily separatedFiveRoutes paths26 :=
  disjoint_of_flatMap_nodup _ _ vertices26_disjoint

theorem walks26_verified : FamilyWalks 26 paths26 := by
  intro r hr
  obtain ⟨_, _, _, _, hh, hl, hb, he, _⟩ := paths26_verified r hr
  exact ⟨trace_of_checked_steps _ _ _ _ hh hl he, hb⟩

theorem paths26_shortest :
    ∀ r ∈ separatedFiveRoutes, (paths26 r).length-1 =
      distance (bits 10 (r.p*r.q)) (bits 10 (endpoint 26 r.p r.q)) := by decide

theorem statistics26 :
    separatedFiveRoutes.length = 55 ∧
    (separatedFiveRoutes.map (fun r => (paths26 r).length-1)).sum = 318 ∧
    separatedFiveRoutes.foldl (fun k r => max k ((paths26 r).length-1)) 0 = 9 ∧
    (separatedFiveRoutes.flatMap paths26).length = 373 := by decide

theorem router26_verified :
    ∀ r ∈ separatedFiveRoutes,
      iterate next26 ((paths26 r).length-1) (r.p*r.q) = endpoint 26 r.p r.q ∧
      next26 (endpoint 26 r.p r.q) = endpoint 26 r.p r.q := by decide

theorem router26_nine_steps :
    ∀ r ∈ separatedFiveRoutes,
      iterate next26 9 (r.p*r.q) = endpoint 26 r.p r.q := by decide

theorem next26_preserves_width : ∀ w : Fin 1024, next26 w.val < 1024 := by decide

theorem next26_step_sound :
    ∀ w : Fin 1024, next26 w.val = w.val ∨
      distance (bits 10 w.val) (bits 10 (next26 w.val)) = 1 := by decide

/-- All distinct ordered prime pairs are covered, via the already verified
complete list of pairs below 32. -/
theorem decoder26_correct_trial (p q : Fin 32)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges next26 (p.val*q.val) (ReverseSentinel.packed 32 26 p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q hp hq hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router26_verified _ hi
  rw [hip, hiq] at hr
  exact ⟨(paths26 separatedFiveRoutes[i]).length-1, hr⟩

theorem decoder26_correct (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    Converges next26 (p.val*q.val) (ReverseSentinel.packed 32 26 p.val q.val) :=
  decoder26_correct_trial p q (ReverseSentinel.prime_to_trial _ hp)
    (ReverseSentinel.prime_to_trial _ hq) hqp

theorem decoder26_nine_steps (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    iterate next26 9 (p.val*q.val) = ReverseSentinel.packed 32 26 p.val q.val := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router26_nine_steps _ hi
  rw [hip, hiq] at hr
  exact hr

/-- Nine fixed applications suffice; terminals absorb any unused steps. -/
def recover26 (N : Nat) : Nat × Nat :=
  let z := iterate next26 9 N
  (z / 32, ReverseSentinel.decode 26 (z % 32))

/-- Actual recovery of both factors through the documented field decoder. -/
theorem recover26_both_factors (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) : recover26 (p.val*q.val) = (p.val,q.val) := by
  have hr := decoder26_nine_steps p q hp hq hqp
  have hu := ReverseSentinel.unpack 32 26 p.val q.val (by decide)
    ReverseSentinel.twenty_seven_not_prime q.isLt hq
  simp only [recover26, hr]
  exact Prod.ext hu.1 hu.2

theorem hamming_sum26 : hammingSum 26 = 318 := by decide

/-- Even intersecting competitors need 318 edges for the c=26 endpoints. -/
theorem aggregate26_optimal (paths : SmallRoute → List Nat)
    (hw : FamilyWalks 26 paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  have h := aggregate_hamming_bound hw
  rw [hamming_sum26] at h
  exact h

/-- Attainment plus a universal lower bound over all six admissible codes. -/
theorem six_sentinel_exact_optimum :
    26 ∈ admissibleConstants ∧ FamilyWalks 26 paths26 ∧
    DisjointFamily separatedFiveRoutes paths26 ∧
    (separatedFiveRoutes.map (fun r => (paths26 r).length-1)).sum = 318 ∧
    ∀ c ∈ admissibleConstants, ∀ paths : SmallRoute → List Nat,
      FamilyWalks c paths → DisjointFamily separatedFiveRoutes paths →
      318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  exact ⟨by decide, walks26_verified, pairwise26_disjoint, statistics26.2.1,
    six_sentinel_aggregate_lower_bound⟩

/-- The same lower bound stated with ordinary primality for every in-range
even sentinel whose code does not collide with an odd-prime code. -/
theorem all_admissible_sentinels_lower_bound (c : Fin 32)
    (hc : c.val % 2 = 0 ∧ ¬ BitRouteCore.IsPrime (c.val+1))
    (paths : SmallRoute → List Nat)
    (hw : FamilyWalks c.val paths) (hd : DisjointFamily separatedFiveRoutes paths) :
    318 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum :=
  six_sentinel_aggregate_lower_bound c.val ((admissible_prime_classification c).mp hc)
    paths hw hd

end ReverseRoutePacking.Sentinel
'''
(RSA/'lean/projects/reverse-route-followup/SentinelCertificates.lean').write_text(text)
print('Wrote SentinelCertificates.lean')
