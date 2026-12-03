import PNRecovery.Endpoint

/-! # Construction and verification of the sparse PN recurrence

By Dom the Developer. All the statements below use the promise N = p*q for
distinct primes q < p. The candidate verifier receives only N and the label.
-/
namespace PnScaling

/-- With the product already supplied, the single nonzero lag takes two subtractions. -/
def sparseLag (N p q : ℕ) : ℕ := N - (p-q)

theorem sparseLag_le_input (N p q : ℕ) : sparseLag N p q ≤ N := Nat.sub_le _ _

theorem sparseLag_rule {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q < p)
    (product : p*q = N) (t : ℕ) : orbit N (t + sparseLag N p q) = orbit N t := by
  subst N
  exact orbit_periodic hp hq ho t

theorem input_lt_twice_outerLength {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    p*q < 2 * outerLength p q := by
  have hsum : outerLength p q + (p-q) = p*q := Nat.sub_add_cancel
    (le_trans (Nat.sub_le p q) (Nat.le_mul_of_pos_right p hq.pos))
  have hm := Nat.mul_le_mul_left p hq.two_le
  have hqpos := hq.pos
  have hgap : p-q < p := by omega
  omega

/-- A single public position in the first period reveals the gap. -/
theorem orbit_half_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    orbit (p*q) (p*q/2) = p*q/2 + (p-q) := by
  have hlo : 2*q ≤ p*q := Nat.mul_le_mul_right q hp.two_le
  have hhi : p*q < 2 * outerLength p q := input_lt_twice_outerLength hq hqp
  have first : q ≤ p*q/2 := by omega
  have last : p*q/2 < outerLength p q := by omega
  rw [orbit_prefix hp hq hqp _ last, if_neg (Nat.not_lt.mpr first)]

theorem period_from_midpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    p*q - (orbit (p*q) (p*q/2) - p*q/2) = outerLength p q := by
  rw [orbit_half_product hp hq hqp, Nat.add_sub_cancel_left] <;> rfl

def pairOfPeriod (N k : ℕ) : ℕ × ℕ :=
  let d := N-k
  let s := Nat.sqrt (d^2 + 4*N)
  ((s+d)/2, (s-d)/2)

theorem pairOfPeriod_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q < p) :
    pairOfPeriod (p*q) (outerLength p q) = (p,q) := by
  unfold pairOfPeriod
  rw [gap_from_outerLength hp hq]
  obtain ⟨h₁, h₂⟩ := PNRecovery.Endpoint.recover_factors_from_gap ho.le
  exact Prod.ext h₁ h₂

def acceptsPeriod (N k : ℕ) : Bool :=
  let a := pairOfPeriod N k
  decide (k ≤ N ∧ 1 < a.2 ∧ a.2 < a.1 ∧ a.1*a.2 = N ∧ a.1-a.2 = N-k)

/-- On the promise domain this public arithmetic check accepts exactly one label. -/
theorem acceptsPeriod_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q < p) :
    acceptsPeriod (p*q) k = true ↔ k = outerLength p q := by
  let u := (pairOfPeriod (p*q) k).1
  let v := (pairOfPeriod (p*q) k).2
  change decide (k ≤ p*q ∧ 1 < v ∧ v < u ∧ u*v = p*q ∧ u-v = p*q-k) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hk, hv, order, product, gap⟩
    have proper : v < p*q := by
      calc
        v = 1*v := (one_mul v).symm
        _ < u*v := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = p*q := product
    have dvd : v ∣ p*q := ⟨u, product.symm.trans (Nat.mul_comm u v)⟩
    rcases proper_divisor_prime_product hp hq hv proper dvd with vp | vq
    · have bad : u=q := Nat.mul_right_cancel hp.pos (by
        calc
          u*p = u*v := by rw [vp]
          _ = p*q := product
          _ = q*p := Nat.mul_comm _ _)
      omega
    · have up : u=p := Nat.mul_right_cancel hq.pos (by simpa only [vq] using product)
      unfold outerLength
      omega
  · intro hk
    have pair : pairOfPeriod (p*q) k = (p,q) := by
      rw [hk]
      exact pairOfPeriod_spec hp hq ho
    have hu : u = p := congrArg Prod.fst pair
    have hv : v = q := congrArg Prod.snd pair
    rw [hu, hv, hk]
    exact ⟨Nat.sub_le _ _, hq.one_lt, ho, rfl, (gap_from_outerLength hp hq).symm⟩

theorem candidate_list_has_answer_iff {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ho : q < p) (candidates : List ℕ) :
    (∃ k ∈ candidates, acceptsPeriod (p*q) k = true) ↔ outerLength p q ∈ candidates := by
  constructor
  · rintro ⟨k, mem, good⟩
    simpa only [(acceptsPeriod_iff hp hq ho).mp good] using mem
  · intro mem
    exact ⟨_, mem, (acceptsPeriod_iff hp hq ho).mpr rfl⟩

end PnScaling

#print axioms PnScaling.sparseLag_rule
#print axioms PnScaling.orbit_half_product
#print axioms PnScaling.pairOfPeriod_spec
#print axioms PnScaling.acceptsPeriod_iff
#print axioms PnScaling.candidate_list_has_answer_iff
