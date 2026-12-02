import Research.PnScaling

/-!
# Cost of literal divisor-swap iteration
Byline: Dom the Developer.
Counts transition calls, not their internal bit operations. The lower bounds
apply to this iterator and do not exclude faster endpoint evaluation.
-/
namespace Research.PnCosts

def orbitWithSteps (N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
      let z := orbitWithSteps N t
      (PnScaling.step N z.1, z.2 + 1)

theorem orbitWithSteps_spec (N t : ℕ) :
    orbitWithSteps N t = (PnScaling.orbit N t, t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [orbitWithSteps, PnScaling.orbit, ih]

def endpointWithSteps (N : ℕ) : ℕ × ℕ := orbitWithSteps N (Nat.sqrt N)

theorem endpoint_transition_count (N : ℕ) :
    (endpointWithSteps N).2 = Nat.sqrt N := by
  simp [endpointWithSteps, orbitWithSteps_spec]

theorem endpoint_value {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    (endpointWithSteps (p*q)).1 = Nat.sqrt (p*q) + (p-q) := by
  simp only [endpointWithSteps, orbitWithSteps_spec]
  exact PnScaling.sqrt_endpoint hp hq hqp

theorem endpoint_steps_ge_small_factor {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    q ≤ (endpointWithSteps (p*q)).2 := by
  rw [endpoint_transition_count]
  exact (PnScaling.sqrt_between_factors hp hq hqp).1

theorem endpoint_steps_ge_power {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hscale : 2 ^ k ≤ q) :
    2 ^ k ≤ (endpointWithSteps (p*q)).2 :=
  le_trans hscale (endpoint_steps_ge_small_factor hp hq hqp)

end Research.PnCosts

#print axioms Research.PnCosts.orbitWithSteps_spec
#print axioms Research.PnCosts.endpoint_transition_count
#print axioms Research.PnCosts.endpoint_value
#print axioms Research.PnCosts.endpoint_steps_ge_small_factor
#print axioms Research.PnCosts.endpoint_steps_ge_power
