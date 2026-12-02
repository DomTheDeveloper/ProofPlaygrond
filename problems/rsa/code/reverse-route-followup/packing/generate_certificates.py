#!/usr/bin/env python3
"""Render the independently verified tiny witnesses as ordinary Lean terms."""
import json
from pathlib import Path

RSA=Path(__file__).resolve().parents[3]
HERE=RSA/"artifacts/reverse-route-followup/packing"
out=['''import PackingCore

/-!
# Complete four- and five-bit current-word decoders

Author: Dom the Developer

All finite certificates use ordinary `decide`, checked by the Lean kernel.
The solver only discovers the displayed witnesses; no solver assertion is
assumed by these proofs.  These are finite tables, not a uniform algorithm.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace ReverseRoutePacking

open ReverseRoutes
''']
for filename,prefix in [('raw_4','rawFour'),('separated_4','separatedFour'),('separated_5_detour2','separatedFive')]:
    data=json.load(open(HERE/(filename+'.json')))
    n=data['operand_width']; sep='true' if data['encoding']=='separated' else 'false'
    b=2**n; width=2*n; universe=b*b
    stats=data['verified_statistics']; count=stats['pair_count']
    routes=data['routes']; rs=prefix+'Routes'; nxt=prefix+'Next'
    records=',\n   '.join('⟨'+str(r['p'])+', '+str(r['q'])+', ['+','.join(map(str,r['words']))+']⟩' for r in routes)
    table=[]
    for r in routes:
        table.extend(f'  | {a} => {b}' for a,b in zip(r['words'],r['words'][1:]))
    out.append(f'''
def {rs} : List SmallRoute :=
  [{records}]

/-- Current-word-only function. Every unlisted word, including each terminal,
is fixed. One application advances one edge on any listed route. -/
def {nxt} : Nat → Nat
'''+ '\n'.join(table)+'''
  | x => x
''')
    out.append(f'''
theorem {prefix}_routes_verified :
    ∀ r ∈ {rs}, RouteValid {n} {sep} {nxt} r := by
  decide

theorem {prefix}_vertices_disjoint :
    ({rs}.flatMap SmallRoute.words).Nodup := by
  decide

theorem {prefix}_pairwise_disjoint :
    DisjointFamily {rs} SmallRoute.words :=
  disjoint_of_flatMap_nodup _ _ {prefix}_vertices_disjoint

theorem {prefix}_genuine_walks : FamilyWalks {n} {sep} {rs} SmallRoute.words := by
  intro r hr
  have h := {prefix}_routes_verified r hr
  exact ⟨valid_trace h, h.2.2.2.2.2.2.1⟩

/-- Completeness for every distinct ordered pair of primes below {b}. -/
theorem {prefix}_domain_complete :
    ∀ p q : Fin {b}, TrialPrime p.val → TrialPrime q.val → q.val < p.val →
      ∃ i : Fin {rs}.length,
        ({rs}[i]).p = p.val ∧ ({rs}[i]).q = q.val := by
  decide

theorem {prefix}_router_verified :
    ∀ r ∈ {rs},
      iterate {nxt} (r.words.length - 1) (r.p*r.q) = endpoint {n} {sep} r.p r.q ∧
      {nxt} (endpoint {n} {sep} r.p r.q) = endpoint {n} {sep} r.p r.q := by
  decide

theorem {prefix}_next_preserves_width :
    ∀ w : Fin {universe}, {nxt} w.val < {universe} := by
  decide

/-- The transition table is a legal cube move or an absorbing self-step
on every word in the fixed-width state space. -/
theorem {prefix}_next_step_sound :
    ∀ w : Fin {universe}, {nxt} w.val = w.val ∨
      distance (bits {width} w.val) (bits {width} ({nxt} w.val)) = 1 := by
  decide

theorem {prefix}_decoder_correct (p q : Fin {b})
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges {nxt} (p.val*q.val) (endpoint {n} {sep} p.val q.val) := by
  obtain ⟨i, hip, hiq⟩ := {prefix}_domain_complete p q hp hq hqp
  have hm : {rs}[i] ∈ {rs} := List.getElem_mem _
  have hr := {prefix}_router_verified _ hm
  rw [hip, hiq] at hr
  exact ⟨({rs}[i]).words.length - 1, hr⟩

theorem {prefix}_statistics :
    {rs}.length = {count} ∧
    ({rs}.map (fun r => r.words.length - 1)).sum = {stats['total_edges']} ∧
    {rs}.foldl (fun longest r => max longest (r.words.length - 1)) 0 = {stats['max_edges']} ∧
    ({rs}.flatMap SmallRoute.words).length = {stats['occupied_words']} := by
  decide

theorem {prefix}_hamming_sum :
    ({rs}.map (fun r => distance (bits {width} (r.p*r.q))
      (bits {width} (endpoint {n} {sep} r.p r.q)))).sum = {stats['hamming_sum']} := by
  decide
''')
    bonus=' + (if r.p = 19 ∧ r.q = 2 then 2 else 0)' if n==5 else ''
    out.append(f'''
theorem {prefix}_route_lengths :
    ∀ r ∈ {rs}, r.words.length - 1 =
      distance (bits {width} (r.p*r.q)) (bits {width} (endpoint {n} {sep} r.p r.q)){bonus} := by
  decide
''')
    if n==4:
        out.append(f'''
/-- Aggregate edge optimum, even among competing walks that may intersect. -/
theorem {prefix}_aggregate_optimal (paths : SmallRoute → List Nat)
    (h : FamilyWalks {n} {sep} {rs} paths) :
    {stats['total_edges']} ≤ ({rs}.map (fun r => (paths r).length - 1)).sum := by
  have hb := family_hamming_lower_bound h
  rw [{prefix}_hamming_sum] at hb
  exact hb
''')
out.append('\nend ReverseRoutePacking\n')
(RSA/'lean/projects/reverse-route-followup/PackingCertificates.lean').write_text('\n'.join(out))
print('Wrote PackingCertificates.lean')
