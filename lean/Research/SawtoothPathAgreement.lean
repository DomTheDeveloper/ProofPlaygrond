import Std

/-!
# Agreement with prime-row sawtooth probes

Author: Dom the Developer

On row `p`, the input is `p*q`. A true right move at a shared pivot of tip `t`
requires the strict public comparison `t < p*q`. A public equality also ends
agreement with a true right move. Before the true terminal pivot, true left
moves agree whenever the target row's tip is below the pivot's tip.
The trace retains just the true right pivots, in traversal order.
-/

namespace Research.SawtoothPathAgreement

theorem leftProbeAgrees {N targetTip pivotTip : Nat}
    (rowBound : N ≤ targetTip) (laterTip : targetTip < pivotTip) : N < pivotTip :=
  Nat.lt_of_le_of_lt rowBound laterTip

theorem terminalAgrees_iff {p q previousPrime : Nat} (hp : 0 < p) :
    p * q = p * previousPrime ↔ q = previousPrime :=
  ⟨Nat.eq_of_mul_eq_mul_left hp, congrArg (p * ·)⟩

theorem rightProbeAgrees_iff {p q t : Nat} (hp : 0 < p) :
    t / p < q ↔ t < p * q := by
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm q p]

/-- Maximum earlier right tip, with the paper's empty-trace convention `0`. -/
def peak : List Nat → Nat
  | [] => 0
  | t :: ts => max t (peak ts)

theorem peak_lt_iff (N : Nat) (positive : 0 < N) (ts : List Nat) :
    peak ts < N ↔ ∀ t ∈ ts, t < N := by
  induction ts with
  | nil => simp [peak, positive]
  | cons t ts ih => rw [peak, Nat.max_lt, ih, List.forall_mem_cons]

/-- Number of consecutive right probes agreeing before the first difference. -/
def agreedCount (N : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => if t < N then Nat.succ (agreedCount N ts) else 0

theorem agreedCount_at_probe_iff (N t : Nat) (later earlier : List Nat) :
    agreedCount N (earlier ++ t :: later) = earlier.length ↔
      (∀ u ∈ earlier, u < N) ∧ N ≤ t := by
  induction earlier with
  | nil =>
    by_cases ht : t < N <;> simp [agreedCount, ht] <;> omega
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, agreedCount, List.forall_mem_cons]
    by_cases hx : x < N
    · simp [hx, ih]
    · simp [hx]

/-- The next true right probe is the first mismatch precisely on this half-open
column interval. Its index in the right-probe trace is `earlier.length`. -/
theorem firstDisagreementBand (p q t : Nat) (hp : 0 < p) (hq : 0 < q)
    (earlier later : List Nat) :
    agreedCount (p*q) (earlier ++ t :: later) = earlier.length ↔
      peak earlier / p < q ∧ q ≤ t / p := by
  rw [agreedCount_at_probe_iff, ← peak_lt_iff _ (Nat.mul_pos hp hq),
    rightProbeAgrees_iff hp]
  have h := rightProbeAgrees_iff (p := p) (q := q) (t := t) hp
  omega

/-- An integer column in this band meets the prescribed cap exactly when the
capped upper endpoint exceeds the strict lower endpoint. -/
theorem integerBandInhabited_iff (p t cap : Nat) (hp : 0 < p)
    (earlier later : List Nat) :
    (∃ q, 0 < q ∧ q ≤ cap ∧
      agreedCount (p*q) (earlier ++ t :: later) = earlier.length) ↔
      peak earlier / p < min cap (t / p) := by
  constructor
  · rintro ⟨q, hq, hc, hf⟩
    obtain ⟨lo, hi⟩ := (firstDisagreementBand p q t hp hq earlier later).mp hf
    exact Nat.lt_of_lt_of_le lo (Nat.le_min.mpr ⟨hc, hi⟩)
  · intro h
    obtain ⟨hc, ht⟩ := Nat.lt_min.mp h
    let q := peak earlier / p + 1
    have hq : 0 < q := Nat.succ_pos _
    refine ⟨q, hq, hc, ?_⟩
    apply (firstDisagreementBand p q t hp hq earlier later).mpr
    exact ⟨Nat.lt_succ_self _, ht⟩

theorem row37_firstDisagreement (q : Nat) (hq : 0 < q) (later : List Nat) :
    agreedCount (37*q) (437 :: 899 :: later) = 1 ↔ 11 < q ∧ q ≤ 24 := by
  exact firstDisagreementBand 37 q 899 (by decide) hq [437] later

end Research.SawtoothPathAgreement
