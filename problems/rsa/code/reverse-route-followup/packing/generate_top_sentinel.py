#!/usr/bin/env python3
"""Append the c=30 witness and bounded optimum to the handwritten theorem prefix."""
import json
from pathlib import Path

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-followup/packing"
data=json.loads((HERE.parent/'alternative_results/n5_sentinel30/result.json').read_text())
data['sentinel']=30
(HERE/'sentinel_30.json').write_text(json.dumps(data,indent=2)+'\n')
marker='-- BEGIN GENERATED FIVE-BIT CERTIFICATE'
target=RSA/'lean/projects/reverse-route-followup/TopSentinel.lean'
prefix=target.read_text().split(marker)[0]
prefix=prefix.removesuffix('end ReverseRoutePacking.TopSentinel\n').rstrip()+'\n\n'
rows=[]; steps=[]
for r in data['routes']:
    rows.append(f"  | {r['p']}, {r['q']} => ["+','.join(map(str,r['words']))+']')
    steps.extend(f'  | {a} => {b}' for a,b in zip(r['words'],r['words'][1:]))
body='''
def paths30 (r : SmallRoute) : List Nat :=
  match r.p, r.q with
'''+ '\n'.join(rows)+'''
  | _, _ => []

/-- One current-word transition; all unlisted words are fixed. -/
def next30 : Nat → Nat
'''+ '\n'.join(steps)+'''
  | w => w

def Valid30 (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 32 ∧
  (paths30 r).head? = some (r.p*r.q) ∧
  (paths30 r).getLast? = some (Sentinel.endpoint 30 r.p r.q) ∧
  (∀ w ∈ paths30 r, w < 1024) ∧
  ReverseRoutePacking.oneBitSteps 10 (paths30 r) = true ∧
  followsNext next30 (paths30 r) = true

instance (r : SmallRoute) : Decidable (Valid30 r) := by
  unfold Valid30
  infer_instance

theorem paths30_verified : ∀ r ∈ separatedFiveRoutes, Valid30 r := by decide

theorem vertices30_disjoint : (separatedFiveRoutes.flatMap paths30).Nodup := by decide

theorem pairwise30_disjoint : DisjointFamily separatedFiveRoutes paths30 :=
  disjoint_of_flatMap_nodup _ _ vertices30_disjoint

theorem walks30_verified : Sentinel.FamilyWalks 30 paths30 := by
  intro r hr
  obtain ⟨_, _, _, _, hh, hl, hb, he, _⟩ := paths30_verified r hr
  exact ⟨trace_of_checked_steps _ _ _ _ hh hl he, hb⟩

theorem paths30_shortest :
    ∀ r ∈ separatedFiveRoutes, (paths30 r).length-1 =
      distance (bits 10 (r.p*r.q)) (bits 10 (Sentinel.endpoint 30 r.p r.q)) := by decide

theorem statistics30 :
    separatedFiveRoutes.length = 55 ∧
    (separatedFiveRoutes.map (fun r => (paths30 r).length-1)).sum = 316 ∧
    separatedFiveRoutes.foldl (fun k r => max k ((paths30 r).length-1)) 0 = 9 ∧
    (separatedFiveRoutes.flatMap paths30).length = 371 := by decide

theorem router30_verified :
    ∀ r ∈ separatedFiveRoutes,
      iterate next30 ((paths30 r).length-1) (r.p*r.q) = Sentinel.endpoint 30 r.p r.q ∧
      next30 (Sentinel.endpoint 30 r.p r.q) = Sentinel.endpoint 30 r.p r.q := by decide

theorem router30_nine_steps :
    ∀ r ∈ separatedFiveRoutes,
      iterate next30 9 (r.p*r.q) = Sentinel.endpoint 30 r.p r.q := by decide

theorem next30_preserves_width : ∀ w : Fin 1024, next30 w.val < 1024 := by decide

theorem next30_step_sound :
    ∀ w : Fin 1024, next30 w.val = w.val ∨
      distance (bits 10 w.val) (bits 10 (next30 w.val)) = 1 := by decide

/-- Completeness uses the verified complete list of ordered pairs below 32. -/
theorem decoder30_correct_trial (p q : Fin 32)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges next30 (p.val*q.val) (ReverseSentinel.packed 32 30 p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q hp hq hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router30_verified _ hi
  rw [hip, hiq] at hr
  exact ⟨(paths30 separatedFiveRoutes[i]).length-1, hr⟩

theorem decoder30_correct (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    Converges next30 (p.val*q.val) (ReverseSentinel.packed 32 30 p.val q.val) :=
  decoder30_correct_trial p q (ReverseSentinel.prime_to_trial _ hp)
    (ReverseSentinel.prime_to_trial _ hq) hqp

theorem decoder30_nine_steps (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) :
    iterate next30 9 (p.val*q.val) = ReverseSentinel.packed 32 30 p.val q.val := by
  obtain ⟨i, hip, hiq⟩ := separatedFive_domain_complete p q
    (ReverseSentinel.prime_to_trial _ hp) (ReverseSentinel.prime_to_trial _ hq) hqp
  have hi : separatedFiveRoutes[i] ∈ separatedFiveRoutes := List.getElem_mem _
  have hr := router30_nine_steps _ hi
  rw [hip, hiq] at hr
  exact hr

/-- Nine fixed applications suffice because reached terminals are absorbing. -/
def recover30 (N : Nat) : Nat × Nat :=
  let z := iterate next30 9 N
  (z / 32, ReverseSentinel.decode 30 (z % 32))

theorem recover30_both_factors (p q : Fin 32)
    (hp : BitRouteCore.IsPrime p.val) (hq : BitRouteCore.IsPrime q.val)
    (hqp : q.val < p.val) : recover30 (p.val*q.val) = (p.val,q.val) := by
  have hr := decoder30_nine_steps p q hp hq hqp
  have hu := top_unpack 32 p.val q.val (by decide) (by have := hq.1; omega) hqp p.isLt
  simp only [recover30, hr]
  exact Prod.ext hu.1 hu.2

theorem hamming_sum30 : Sentinel.hammingSum 30 = 316 := by decide

theorem aggregate30_optimal (paths : SmallRoute → List Nat)
    (hw : Sentinel.FamilyWalks 30 paths) :
    316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  have h := Sentinel.aggregate_hamming_bound hw
  rw [hamming_sum30] at h
  exact h

/-- This finite bound includes every constant, even codes that cannot
support a valid disjoint decoder. The only exception is c=14. -/
theorem all_constants_hamming_except14 :
    ∀ c : Fin 32, c.val ≠ 14 → 316 ≤ Sentinel.hammingSum c.val := by decide

/-- Lower bound over every possible five-bit constant for the smaller
factor two, with the odd-prime code fixed at q-1. -/
theorem all_constants_aggregate_lower_bound (c : Fin 32)
    (paths : SmallRoute → List Nat)
    (hw : Sentinel.FamilyWalks c.val paths)
    (hd : DisjointFamily separatedFiveRoutes paths) :
    316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  by_cases hc : c.val = 14
  · have hw14 : Sentinel.FamilyWalks 14 paths := by simpa [hc] using hw
    have h := Sentinel.fourteen_aggregate_lower_bound paths hw14 hd
    omega
  · exact Nat.le_trans (all_constants_hamming_except14 c hc)
      (Sentinel.aggregate_hamming_bound hw)

/-- The c=30 family attains the exact optimum over all 32 constants.
This theorem does not vary the odd-prime code or the cube edge relation. -/
theorem all_constants_exact_optimum :
    Sentinel.FamilyWalks 30 paths30 ∧
    DisjointFamily separatedFiveRoutes paths30 ∧
    (separatedFiveRoutes.map (fun r => (paths30 r).length-1)).sum = 316 ∧
    ∀ c : Fin 32, ∀ paths : SmallRoute → List Nat,
      Sentinel.FamilyWalks c.val paths → DisjointFamily separatedFiveRoutes paths →
      316 ≤ (separatedFiveRoutes.map (fun r => (paths r).length-1)).sum := by
  exact ⟨walks30_verified, pairwise30_disjoint, statistics30.2.1,
    all_constants_aggregate_lower_bound⟩

end ReverseRoutePacking.TopSentinel
'''
target.write_text(prefix+marker+'\n'+body)
print('Wrote TopSentinel.lean and sentinel_30.json')
