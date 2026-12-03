import Sieve.Order
import Sieve.Conjunction

/-!
# Resource ledgers, conditional combination costs, and arithmetic widths

Costs below are natural-number charges in one explicitly chosen common unit.
The ledger does not assert that a declared charge is physical machine time.
Storage fields count records, not bytes. Switching treats the old construction
cost as sunk and charges the new construction, setup, and transition costs.

Profiles measure actual conditional populations on the supplied finite list;
no independence of tests is assumed. Width theorems are arithmetic theorems.
An arithmetic tariff becomes a bit-runtime bound only after a separate proof
that the implementation of the arithmetic primitive satisfies that tariff.
-/

namespace CertifiedSieve.ResourceCost

structure Ledger where
  build : Nat
  setup : Nat
  online : Nat
  verify : Nat
  indexRecords : Nat
  peakRecords : Nat
  deriving Repr, BEq

def fixedCost (l : Ledger) : Nat := l.build + l.setup

def perUseCost (l : Ledger) : Nat := l.online + l.verify

def totalCost (l : Ledger) (uses : Nat) : Nat :=
  fixedCost l + uses * perUseCost l

def switchCost (next : Ledger) (transition uses : Nat) : Nat :=
  transition + totalCost next uses

/-- Exact comparison of the supplied charges, including the new memory bound. -/
def switchCheck (current next : Ledger) (transition uses budget : Nat) : Bool :=
  decide (next.peakRecords ≤ budget ∧
    switchCost next transition uses ≤ uses * perUseCost current)

theorem totalCost_zero (l : Ledger) : totalCost l 0 = fixedCost l := by
  simp [totalCost]

theorem totalCost_one (l : Ledger) :
    totalCost l 1 = l.build + l.setup + l.online + l.verify := by
  simp [totalCost, fixedCost, perUseCost, Nat.add_assoc]

theorem totalCost_add_uses (l : Ledger) (a b : Nat) :
    totalCost l (a + b) + fixedCost l = totalCost l a + totalCost l b := by
  simp [totalCost, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem switchCheck_iff (current next : Ledger) (transition uses budget : Nat) :
    switchCheck current next transition uses budget = true ↔
      next.peakRecords ≤ budget ∧
      switchCost next transition uses ≤ uses * perUseCost current := by
  simp [switchCheck]

theorem switch_break_even_iff (current next : Ledger) (transition uses saving : Nat)
    (difference : perUseCost current = perUseCost next + saving) :
    switchCost next transition uses ≤ uses * perUseCost current ↔
      transition + fixedCost next ≤ uses * saving := by
  simp only [switchCost, totalCost, difference, Nat.mul_add]
  omega

theorem switch_strict_break_even_iff (current next : Ledger)
    (transition uses saving : Nat)
    (difference : perUseCost current = perUseCost next + saving) :
    switchCost next transition uses < uses * perUseCost current ↔
      transition + fixedCost next < uses * saving := by
  simp only [switchCost, totalCost, difference, Nat.mul_add]
  omega

theorem no_saving_no_repayment (current next : Ledger) (transition uses : Nat)
    (noSaving : perUseCost current ≤ perUseCost next)
    (positive : 0 < transition + fixedCost next) :
    uses * perUseCost current < switchCost next transition uses := by
  have h := Nat.mul_le_mul_left uses noSaving
  simp only [switchCost, totalCost]
  omega

/-- The reuse threshold has the stated meaning only for positive savings. -/
def breakEvenUses (overhead saving : Nat) : Nat := (overhead + saving - 1) / saving

theorem breakEvenUses_le_iff (overhead saving uses : Nat) (positive : 0 < saving) :
    breakEvenUses overhead saving ≤ uses ↔ overhead ≤ uses * saving := by
  rw [breakEvenUses, Nat.div_le_iff_le_mul positive]
  omega

theorem breakEvenUses_minimal (overhead saving : Nat) (positive : 0 < saving) :
    overhead ≤ breakEvenUses overhead saving * saving ∧
      ∀ uses, uses < breakEvenUses overhead saving → uses * saving < overhead := by
  constructor
  · exact (breakEvenUses_le_iff overhead saving _ positive).mp (Nat.le_refl _)
  · intro uses smaller
    have h : ¬ (overhead ≤ uses * saving) := by
      intro reached
      have := (breakEvenUses_le_iff overhead saving uses positive).mpr reached
      omega
    omega

theorem switch_preserves_output {α β : Type} (oldRun newRun : α → β)
    (same : ∀ input, newRun input = oldRun input)
    (current next : Ledger) (transition uses budget : Nat)
    (accepted : switchCheck current next transition uses budget = true)
    (input : α) :
    newRun input = oldRun input ∧ next.peakRecords ≤ budget ∧
      switchCost next transition uses ≤ uses * perUseCost current := by
  exact ⟨same input, (switchCheck_iff current next transition uses budget).mp accepted⟩

structure Interval where
  lower : Nat
  upper : Nat
  deriving Repr, BEq

def Covers (estimate : Interval) (actual : Nat) : Prop :=
  estimate.lower ≤ actual ∧ actual ≤ estimate.upper

def robustDominates (left right : Interval) : Bool := decide (left.upper ≤ right.lower)

theorem robustDominates_sound (left right : Interval) (a b : Nat)
    (ha : Covers left a) (hb : Covers right b)
    (accepted : robustDominates left right = true) : a ≤ b := by
  have h : left.upper ≤ right.lower := by simpa [robustDominates] using accepted
  exact Nat.le_trans ha.2 (Nat.le_trans h hb.1)

theorem overlapping_intervals_need_not_order :
    Covers ⟨2, 8⟩ 7 ∧ Covers ⟨4, 9⟩ 5 ∧ ¬ (7 ≤ 5) ∧
    robustDominates ⟨2, 8⟩ ⟨4, 9⟩ = false := by
  simp [Covers, robustDominates]

/-- Time intervals and peak bounds must be justified for the workload at hand. -/
def robustSwitch (nextTotal stayTotal : Interval) (newPeak budget : Nat) : Bool :=
  decide (newPeak ≤ budget) && robustDominates nextTotal stayTotal

theorem robustSwitch_sound (nextTotal stayTotal : Interval)
    (switchActual stayActual newPeak budget : Nat)
    (hn : Covers nextTotal switchActual) (hc : Covers stayTotal stayActual)
    (accepted : robustSwitch nextTotal stayTotal newPeak budget = true) :
    newPeak ≤ budget ∧ switchActual ≤ stayActual := by
  have h : newPeak ≤ budget ∧ robustDominates nextTotal stayTotal = true := by
    simpa [robustSwitch] using accepted
  exact ⟨h.1, robustDominates_sound _ _ _ _ hn hc h.2⟩

structure StageRow where
  entered : Nat
  retained : Nat
  work : Nat
  deriving Repr, BEq

def stageProfile {α : Type} : List (Order.WeightedTest α) → List α → List StageRow
  | [], _ => []
  | (test, weight) :: rest, xs =>
      let survivors := xs.filter test
      ⟨xs.length, survivors.length, weight * xs.length⟩ :: stageProfile rest survivors

def profileWork (rows : List StageRow) : Nat := (rows.map StageRow.work).sum

theorem stageProfile_length {α : Type} (tests : List (Order.WeightedTest α))
    (xs : List α) : (stageProfile tests xs).length = tests.length := by
  induction tests generalizing xs with
  | nil => rfl
  | cons pc rest ih => cases pc; simp [stageProfile, ih]

theorem stageProfile_work {α : Type} (tests : List (Order.WeightedTest α))
    (xs : List α) : profileWork (stageProfile tests xs) =
      (Order.weightedPipeline tests xs).2 := by
  induction tests generalizing xs with
  | nil => rfl
  | cons pc rest ih =>
    cases pc
    simp [stageProfile, profileWork, Order.weightedPipeline, ← ih]

theorem stageProfile_append {α : Type}
    (left right : List (Order.WeightedTest α)) (xs : List α) :
    stageProfile (left ++ right) xs = stageProfile left xs ++
      stageProfile right (Order.weightedPipeline left xs).1 := by
  induction left generalizing xs with
  | nil => rfl
  | cons pc rest ih => cases pc; simp [stageProfile, Order.weightedPipeline, ih]

theorem weighted_output_length_le {α : Type}
    (tests : List (Order.WeightedTest α)) (xs : List α) :
    (Order.weightedPipeline tests xs).1.length ≤ xs.length := by
  induction tests generalizing xs with
  | nil => exact Nat.le_refl _
  | cons pc rest ih =>
    cases pc with
    | mk test weight => exact Nat.le_trans (ih _) (List.length_filter_le _ _)

theorem weighted_work_le {α : Type}
    (tests : List (Order.WeightedTest α)) (xs : List α) :
    (Order.weightedPipeline tests xs).2 ≤ (tests.map Prod.snd).sum * xs.length := by
  induction tests generalizing xs with
  | nil => simp [Order.weightedPipeline]
  | cons pc rest ih =>
    cases pc with
    | mk test weight =>
      have bound := Nat.le_trans (ih (xs.filter test))
        (Nat.mul_le_mul_left _ (List.length_filter_le test xs))
      simpa [Order.weightedPipeline, Nat.add_mul] using
        Nat.add_le_add_left bound (weight * xs.length)

theorem two_pass_cost {α : Type} (p q : α → Bool) (a b : Nat) (xs : List α) :
    (Order.weightedPipeline [(p, a), (q, b)] xs).2 =
      a * xs.length + b * (xs.filter p).length := by
  simp [Order.weightedPipeline]

theorem three_pass_cost {α : Type} (p q r : α → Bool) (a b c : Nat) (xs : List α) :
    (Order.weightedPipeline [(p, a), (q, b), (r, c)] xs).2 =
      a * xs.length + b * (xs.filter p).length +
        c * ((xs.filter p).filter q).length := by
  simp [Order.weightedPipeline, Nat.add_assoc]

theorem four_pass_cost {α : Type} (p q r s : α → Bool)
    (a b c d : Nat) (xs : List α) :
    (Order.weightedPipeline [(p, a), (q, b), (r, c), (s, d)] xs).2 =
      a * xs.length + b * (xs.filter p).length +
        c * ((xs.filter p).filter q).length +
        d * (((xs.filter p).filter q).filter r).length := by
  simp [Order.weightedPipeline, Nat.add_assoc]

def verificationCost {α : Type} (tests : List (Order.WeightedTest α))
    (xs : List α) (verifyWeight : Nat) : Nat :=
  let result := Order.weightedPipeline tests xs
  result.2 + verifyWeight * result.1.length

/-- General N-pass threshold; planning/build charges are supplied as `setup`. -/
theorem combined_prefilter_break_even_iff {α : Type}
    (tests : List (Order.WeightedTest α)) (xs : List α)
    (setup uses verifyWeight : Nat) :
    setup + uses * verificationCost tests xs verifyWeight ≤
        uses * (verifyWeight * xs.length) ↔
      setup + uses * (Order.weightedPipeline tests xs).2 ≤
        uses * (verifyWeight * (xs.length - (Order.weightedPipeline tests xs).1.length)) := by
  have lengths := weighted_output_length_le tests xs
  have decompose : xs.length = (Order.weightedPipeline tests xs).1.length +
      (xs.length - (Order.weightedPipeline tests xs).1.length) := by omega
  simp only [verificationCost]
  rw [decompose]
  simp only [Nat.add_sub_cancel_left, Nat.mul_add]
  omega

theorem filter_before_verifier_exact {α : Type}
    (prefilter verifier : α → Bool) (xs : List α)
    (sound : ∀ x, x ∈ xs → verifier x = true → prefilter x = true) :
    (xs.filter prefilter).filter verifier = xs.filter verifier := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht : ∀ y, y ∈ xs → verifier y = true → prefilter y = true := by
      intro y hy hv
      exact sound y (by simp [hy]) hv
    have hx := sound x (by simp)
    cases hp : prefilter x <;> cases hv : verifier x <;>
      simp [List.filter_cons, hp, hv, ih ht] at *

theorem same_marginals_different_combination :
    ([0, 1, 2, 3].filter (fun x : Nat => x % 2 == 0)).length = 2 ∧
    ([0, 1, 2, 3].filter (fun x : Nat => x % 2 == 1)).length = 2 ∧
    ((([0, 1, 2, 3].filter (fun x : Nat => x % 2 == 0)).filter
      (fun x : Nat => x % 2 == 0)).length = 2) ∧
    ((([0, 1, 2, 3].filter (fun x : Nat => x % 2 == 0)).filter
      (fun x : Nat => x % 2 == 1)).length = 0) := by
  decide

/-- Operand-dependent charges allow arithmetic-size-sensitive accounting. -/
def variablePipeline {ι α : Type} (eval : ι → α → Bool)
    (charge : ι → α → Nat) : List ι → List α → List α × Nat
  | [], xs => (xs, 0)
  | label :: labels, xs =>
      let tail := variablePipeline eval charge labels (xs.filter (eval label))
      (tail.1, (xs.map (charge label)).sum + tail.2)

theorem variablePipeline_output {ι α : Type} (eval : ι → α → Bool)
    (charge : ι → α → Nat) (weight : ι → Nat) (labels : List ι) (xs : List α) :
    (variablePipeline eval charge labels xs).1 =
      (Order.weightedPipeline (labels.map (fun i => (eval i, weight i))) xs).1 := by
  induction labels generalizing xs with
  | nil => rfl
  | cons label labels ih => simp [variablePipeline, Order.weightedPipeline, ih]

theorem sum_charges_le {α : Type} (charge : α → Nat) (bound : Nat)
    (xs : List α) (upper : ∀ x, x ∈ xs → charge x ≤ bound) :
    (xs.map charge).sum ≤ bound * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := upper x (by simp)
    have ht : ∀ y, y ∈ xs → charge y ≤ bound := by
      intro y hy
      exact upper y (by simp [hy])
    simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add hx (ih ht)

theorem variablePipeline_upper {ι α : Type} (eval : ι → α → Bool)
    (charge : ι → α → Nat) (weight : ι → Nat) (labels : List ι) (xs : List α)
    (upper : ∀ label, label ∈ labels → ∀ x, x ∈ xs → charge label x ≤ weight label) :
    (variablePipeline eval charge labels xs).2 ≤
      (Order.weightedPipeline (labels.map (fun i => (eval i, weight i))) xs).2 := by
  induction labels generalizing xs with
  | nil => exact Nat.le_refl _
  | cons label labels ih =>
    have first := sum_charges_le (charge label) (weight label) xs
      (upper label (by simp))
    have tail : ∀ label', label' ∈ labels → ∀ x, x ∈ xs.filter (eval label) →
        charge label' x ≤ weight label' := by
      intro label' hl x hx
      exact upper label' (by simp [hl]) x (List.mem_filter.mp hx).1
    simpa [variablePipeline, Order.weightedPipeline] using Nat.add_le_add first (ih _ tail)

/-- Binary length, with zero represented by the empty bit sequence. -/
def bitWidth (n : Nat) : Nat :=
  if h : n = 0 then 0 else bitWidth (n / 2) + 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem bitWidth_zero : bitWidth 0 = 0 := by simp [bitWidth]

theorem bitWidth_upper (n : Nat) : n < 2 ^ bitWidth n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · simp [hz, bitWidth]
    · have hq := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      have hr := Nat.mod_lt n (by decide : 0 < 2)
      have he := Nat.mod_add_div n 2
      rw [bitWidth, dif_neg hz, Nat.pow_succ]
      omega

theorem bitWidth_le_of_lt_pow (n width : Nat) (fits : n < 2 ^ width) :
    bitWidth n ≤ width := by
  induction width generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using fits
    simp [hz, bitWidth]
  | succ width ih =>
    by_cases hz : n = 0
    · simp [hz, bitWidth]
    · rw [bitWidth, dif_neg hz]
      apply Nat.succ_le_succ
      apply ih
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [Nat.pow_succ] using fits

theorem bitWidth_le_iff (n width : Nat) : bitWidth n ≤ width ↔ n < 2 ^ width := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (bitWidth_upper n) (Nat.pow_le_pow_right (by decide) h)
  · exact bitWidth_le_of_lt_pow n width

theorem bitWidth_monotone (a b : Nat) (h : a ≤ b) : bitWidth a ≤ bitWidth b :=
  bitWidth_le_of_lt_pow a (bitWidth b) (Nat.lt_of_le_of_lt h (bitWidth_upper b))

theorem bitWidth_mul_le (a b : Nat) :
    bitWidth (a * b) ≤ bitWidth a + bitWidth b := by
  apply bitWidth_le_of_lt_pow
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (bitWidth_upper a) (bitWidth_upper b)

theorem lcm_le_product (a b : Nat) : Nat.lcm a b ≤ a * b :=
  Nat.div_le_self _ _

theorem bitWidth_lcm_le (a b : Nat) :
    bitWidth (Nat.lcm a b) ≤ bitWidth a + bitWidth b :=
  Nat.le_trans (bitWidth_monotone _ _ (lcm_le_product a b)) (bitWidth_mul_le a b)

theorem combinedModulus_le_product_all (moduli : List Nat) :
    Conjunction.combinedModulus moduli ≤ Conjunction.productModuli moduli := by
  induction moduli with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    exact Nat.le_trans (lcm_le_product m _) (Nat.mul_le_mul_left m ih)

theorem combined_width_le_sum (m : Nat) (ms : List Nat) :
    bitWidth (Conjunction.combinedModulus (m :: ms)) ≤
      ((m :: ms).map bitWidth).sum := by
  induction ms generalizing m with
  | nil => simp [Conjunction.combinedModulus]
  | cons n ns ih =>
    exact Nat.le_trans (bitWidth_lcm_le m (Conjunction.combinedModulus (n :: ns)))
      (Nat.add_le_add_left (ih n) (bitWidth m))

theorem combined_width_empty : bitWidth (Conjunction.combinedModulus []) = 1 := by
  simp [Conjunction.combinedModulus, bitWidth]

theorem monotone_tariff_fused_bound (tariff : Nat → Nat)
    (monotone : ∀ a b, a ≤ b → tariff a ≤ tariff b) (m : Nat) (ms : List Nat) :
    tariff (bitWidth (Conjunction.combinedModulus (m :: ms))) ≤
      tariff (((m :: ms).map bitWidth).sum) :=
  monotone _ _ (combined_width_le_sum m ms)

/-- A concrete symbolic tariff, not a proved implementation bit-time bound. -/
def quadraticTariff (modulus : Nat) : Nat := bitWidth modulus * bitWidth modulus

def tariffTests (moduli : List Nat) : List (Order.WeightedTest Nat) :=
  moduli.map (fun m => ((fun x => decide (x % m = 0)), quadraticTariff m))

theorem fewer_calls_can_cost_more_under_width_tariff :
    Cost.pipeline [(fun x : Nat => decide (x % 3 = 0)),
      (fun x : Nat => decide (x % 5 = 0))] [0] = ([0], 2) ∧
    Cost.pipeline [(fun x : Nat => decide (x % 15 = 0))] [0] = ([0], 1) ∧
    Order.weightedPipeline (tariffTests [3, 5]) [0] = ([0], 13) ∧
    Order.weightedPipeline (tariffTests [15]) [0] = ([0], 16) := by
  have h3 : bitWidth 3 = 2 := by simp [bitWidth]
  have h5 : bitWidth 5 = 3 := by simp [bitWidth]
  have h15 : bitWidth 15 = 4 := by simp [bitWidth]
  simp [tariffTests, quadraticTariff, h3, h5, h15,
    Order.weightedPipeline, Cost.pipeline_cons, Cost.pipeline, Cost.countedFilter_spec]

end CertifiedSieve.ResourceCost

#print axioms CertifiedSieve.ResourceCost.totalCost_zero
#print axioms CertifiedSieve.ResourceCost.totalCost_one
#print axioms CertifiedSieve.ResourceCost.totalCost_add_uses
#print axioms CertifiedSieve.ResourceCost.switchCheck_iff
#print axioms CertifiedSieve.ResourceCost.switch_break_even_iff
#print axioms CertifiedSieve.ResourceCost.switch_strict_break_even_iff
#print axioms CertifiedSieve.ResourceCost.no_saving_no_repayment
#print axioms CertifiedSieve.ResourceCost.breakEvenUses_le_iff
#print axioms CertifiedSieve.ResourceCost.breakEvenUses_minimal
#print axioms CertifiedSieve.ResourceCost.switch_preserves_output
#print axioms CertifiedSieve.ResourceCost.robustDominates_sound
#print axioms CertifiedSieve.ResourceCost.overlapping_intervals_need_not_order
#print axioms CertifiedSieve.ResourceCost.robustSwitch_sound
#print axioms CertifiedSieve.ResourceCost.stageProfile_length
#print axioms CertifiedSieve.ResourceCost.stageProfile_work
#print axioms CertifiedSieve.ResourceCost.stageProfile_append
#print axioms CertifiedSieve.ResourceCost.weighted_output_length_le
#print axioms CertifiedSieve.ResourceCost.weighted_work_le
#print axioms CertifiedSieve.ResourceCost.two_pass_cost
#print axioms CertifiedSieve.ResourceCost.three_pass_cost
#print axioms CertifiedSieve.ResourceCost.four_pass_cost
#print axioms CertifiedSieve.ResourceCost.combined_prefilter_break_even_iff
#print axioms CertifiedSieve.ResourceCost.filter_before_verifier_exact
#print axioms CertifiedSieve.ResourceCost.same_marginals_different_combination
#print axioms CertifiedSieve.ResourceCost.variablePipeline_output
#print axioms CertifiedSieve.ResourceCost.sum_charges_le
#print axioms CertifiedSieve.ResourceCost.variablePipeline_upper
#print axioms CertifiedSieve.ResourceCost.bitWidth_zero
#print axioms CertifiedSieve.ResourceCost.bitWidth_upper
#print axioms CertifiedSieve.ResourceCost.bitWidth_le_of_lt_pow
#print axioms CertifiedSieve.ResourceCost.bitWidth_le_iff
#print axioms CertifiedSieve.ResourceCost.bitWidth_monotone
#print axioms CertifiedSieve.ResourceCost.bitWidth_mul_le
#print axioms CertifiedSieve.ResourceCost.lcm_le_product
#print axioms CertifiedSieve.ResourceCost.bitWidth_lcm_le
#print axioms CertifiedSieve.ResourceCost.combinedModulus_le_product_all
#print axioms CertifiedSieve.ResourceCost.combined_width_le_sum
#print axioms CertifiedSieve.ResourceCost.combined_width_empty
#print axioms CertifiedSieve.ResourceCost.monotone_tariff_fused_bound
#print axioms CertifiedSieve.ResourceCost.fewer_calls_can_cost_more_under_width_tariff
