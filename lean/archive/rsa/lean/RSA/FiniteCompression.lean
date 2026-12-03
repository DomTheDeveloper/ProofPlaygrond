import RSA.GeneralizedSieve
import RSA.ObservationFibres
import RSA.PredicateCost

/-!
# Finite representative compression with fibre reconstruction

An explicit map `c` assigns a representative to each original candidate.
`representatives` removes repeated representative labels, and `compressFilter`
tests those labels before reconstructing accepted fibres in original input
order. With on-domain idempotence and a fibre-constant Boolean test, the result
is exactly ordinary filtering, including all duplicate candidate occurrences.
`ClosedOn` separately guarantees that representative labels are original
domain members; this closure is not needed for the filtering equality itself.

A representative need not satisfy an arbitrary solution predicate `Good`.
Without fibre constancy of `Good`, completeness applies to the existential
image predicate `ImageGood`, or to the fully reconstructed original candidates.
A singleton representative identifies a fibre, not necessarily one original
candidate. The recovery and singleton theorems retain these distinctions.

`compressedPass` counts only applications of the supplied Boolean predicate,
using the existing `PredicateCost.pass` evaluator. Computing representatives,
deduplicating labels, membership checks during reconstruction, and emitting
the reconstructed list are outside that counter. No machine-time or arithmetic
search bound is asserted, and no arithmetic target is implemented here.
-/

namespace RSA.FiniteCompression

open RSA.GeneralizedSieve RSA.ObservationFibres RSA.PredicateCost

universe u

variable {α : Type u} {Good : α → Prop}

def IdempotentOn (c : α → α) (domain : List α) : Prop :=
  ∀ x, x ∈ domain → c (c x) = c x

def ClosedOn (c : α → α) (domain : List α) : Prop :=
  ∀ x, x ∈ domain → c x ∈ domain

/-- The solution predicate, not merely the Boolean filter, is constant on fibres. -/
def GoodRespects (c : α → α) (Good : α → Prop) : Prop :=
  ∀ x y, c x = c y → (Good x ↔ Good y)

/-- A label is the image of some genuine solution; the label need not itself be good. -/
def ImageGood (c : α → α) (Good : α → Prop) (label : α) : Prop :=
  ∃ x, Good x ∧ c x = label

def representatives [BEq α] (c : α → α) (domain : List α) : List α :=
  (domain.map c).eraseDups

/-- Reconstruct fibres by filtering the original input, preserving its order. -/
def reconstruct [BEq α] (c : α → α) (accepted : List α) (domain : List α) : List α :=
  domain.filter (fun x => accepted.contains (c x))

def compressFilter [BEq α] (c : α → α) (test : α → Bool)
    (domain : List α) : List α :=
  reconstruct c ((representatives c domain).filter test) domain

theorem mem_representatives [BEq α] [LawfulBEq α]
    (c : α → α) (domain : List α) (label : α) :
    label ∈ representatives c domain ↔ ∃ x, x ∈ domain ∧ c x = label := by
  simp only [representatives, List.mem_eraseDups, List.mem_map]

private theorem eraseDups_nodup_length [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | x :: tail =>
    rw [List.eraseDups_cons]
    have ih := eraseDups_nodup_length (tail.filter (fun y => !(y == x)))
    constructor
    · apply List.nodup_cons.mpr
      constructor
      · simp [List.mem_eraseDups]
      · exact ih.1
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans ih.2 (List.length_filter_le _ _))
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem representatives_nodup_length [BEq α] [LawfulBEq α]
    (c : α → α) (domain : List α) :
    (representatives c domain).Nodup ∧
      (representatives c domain).length ≤ domain.length := by
  simpa [representatives] using eraseDups_nodup_length (domain.map c)

theorem representatives_closed [BEq α] [LawfulBEq α]
    (c : α → α) (domain : List α) (closed : ClosedOn c domain)
    (label : α) (member : label ∈ representatives c domain) : label ∈ domain := by
  rcases (mem_representatives c domain label).mp member with ⟨x, hx, rfl⟩
  exact closed x hx

theorem representatives_fixed [BEq α] [LawfulBEq α]
    (c : α → α) (domain : List α) (idem : IdempotentOn c domain)
    (label : α) (member : label ∈ representatives c domain) : c label = label := by
  rcases (mem_representatives c domain label).mp member with ⟨x, hx, rfl⟩
  exact idem x hx

theorem mem_reconstruct [BEq α] [LawfulBEq α]
    (c : α → α) (accepted domain : List α) (x : α) :
    x ∈ reconstruct c accepted domain ↔ x ∈ domain ∧ c x ∈ accepted := by
  simp only [reconstruct, List.mem_filter, List.contains_iff_mem]

theorem test_at_representative (c : α → α) (test : α → Bool)
    (domain : List α) (idem : IdempotentOn c domain) (respects : Respects c test)
    (x : α) (hx : x ∈ domain) : test (c x) = test x :=
  respects (c x) x (idem x hx)

/-- Acceptance of the represented fibre is exactly acceptance of the original entry. -/
theorem lifted_membership_iff [BEq α] [LawfulBEq α]
    (c : α → α) (test : α → Bool) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c test) (x : α) :
    (x ∈ domain ∧ c x ∈ (representatives c domain).filter test) ↔
      x ∈ domain.filter test := by
  constructor
  · rintro ⟨hx, accepted⟩
    have ht := (List.mem_filter.mp accepted).2
    rw [test_at_representative c test domain idem respects x hx] at ht
    exact List.mem_filter.mpr ⟨hx, ht⟩
  · intro accepted
    rcases List.mem_filter.mp accepted with ⟨hx, ht⟩
    refine ⟨hx, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact (mem_representatives c domain (c x)).mpr ⟨x, hx, rfl⟩
    · rw [test_at_representative c test domain idem respects x hx]
      exact ht

/-- Exact list equality, retaining input order and every duplicate occurrence. -/
theorem compressFilter_eq_filter [BEq α] [LawfulBEq α]
    (c : α → α) (test : α → Bool) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c test) :
    compressFilter c test domain = domain.filter test := by
  unfold compressFilter reconstruct
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  simpa only [List.mem_filter, hx, true_and] using
    lifted_membership_iff c test domain idem respects x

theorem compressFilter_eq_run [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep) :
    compressFilter c f.keep domain = run f domain :=
  compressFilter_eq_filter c f.keep domain idem respects

/-- Reconstruction preserves all genuine solutions without requiring `GoodRespects`. -/
theorem compressFilter_complete [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep)
    (complete : Complete Good domain) : Complete Good (compressFilter c f.keep domain) := by
  rw [compressFilter_eq_run c f domain idem respects]
  exact run_complete f domain complete

theorem compressFilter_exact_on [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep)
    (separating : SeparatingOn f domain) (x : α) :
    x ∈ compressFilter c f.keep domain ↔ x ∈ domain ∧ Good x := by
  rw [compressFilter_eq_run c f domain idem respects]
  exact exact_on f domain separating x

/-- A singleton reconstructed original is good only with coverage and existence. -/
theorem compressFilter_singleton_correct [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep)
    (complete : Complete Good domain) (existsGood : ∃ x, Good x)
    (w : α) (singleton : compressFilter c f.keep domain = [w]) : Good w := by
  rw [compressFilter_eq_run c f domain idem respects] at singleton
  exact singleton_correct f domain complete existsGood w singleton

/-- Compression covers the image of every solution; it does not assert `Good label`. -/
theorem representatives_complete_image [BEq α] [LawfulBEq α]
    (c : α → α) (domain : List α) (complete : Complete Good domain) :
    Complete (ImageGood c Good) (representatives c domain) := by
  intro label hg
  rcases hg with ⟨x, good, same⟩
  exact (mem_representatives c domain label).mpr ⟨x, complete x good, same⟩

/-- Recovering goodness from a representative requires constancy of `Good` itself. -/
theorem good_at_representative (c : α → α) (domain : List α)
    (idem : IdempotentOn c domain) (goodRespects : GoodRespects c Good)
    (x : α) (hx : x ∈ domain) : Good (c x) ↔ Good x :=
  goodRespects (c x) x (idem x hx)

/-- A single accepted representative identifies only the fibre of each solution. -/
theorem singleton_representative_identifies_fibre [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep)
    (complete : Complete Good domain) (label : α)
    (singleton : (representatives c domain).filter f.keep = [label])
    (x : α) (good : Good x) : c x = label := by
  have hx := complete x good
  have accepted : c x ∈ (representatives c domain).filter f.keep := by
    apply List.mem_filter.mpr
    constructor
    · exact (mem_representatives c domain (c x)).mpr ⟨x, hx, rfl⟩
    · rw [test_at_representative c f.keep domain idem respects x hx]
      exact f.preserves x good
  rw [singleton] at accepted
  exact List.mem_singleton.mp accepted

/-- Existence and fibre constancy make the singleton representative itself good.
This still does not imply that the original solution is unique. -/
theorem singleton_representative_good [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep)
    (complete : Complete Good domain) (goodRespects : GoodRespects c Good)
    (existsGood : ∃ x, Good x) (label : α)
    (singleton : (representatives c domain).filter f.keep = [label]) : Good label := by
  rcases existsGood with ⟨x, good⟩
  have same := singleton_representative_identifies_fibre c f domain idem respects
    complete label singleton x good
  exact same ▸ (good_at_representative c domain idem goodRespects x (complete x good)).mpr good

/-- Canonicalization can produce a bad singleton label despite solution existence.
Here goodness is equality to `true`; full reconstruction still retains both entries. -/
theorem singleton_representative_counterexample :
    IdempotentOn (fun _ : Bool => false) [false, true] ∧
    ClosedOn (fun _ : Bool => false) [false, true] ∧
    Complete (fun x : Bool => x = true) [false, true] ∧
    (∃ x : Bool, x = true) ∧
    (representatives (fun _ : Bool => false) [false, true]).filter (fun _ => true) = [false] ∧
    ¬ ((false : Bool) = true) ∧
    compressFilter (fun _ : Bool => false) (fun _ => true) [false, true] = [false, true] := by
  refine ⟨?_, ?_, ?_, ⟨true, rfl⟩, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro _ _
    simp
  · intro x hx
    simp [hx]
  · decide
  · decide
  · decide

/-- Evaluate once per represented label, then reconstruct using membership checks.
Only the predicate-application counter from `pass` is retained. -/
def compressedPass [BEq α] (c : α → α) (f : CertifiedFilter Good)
    (domain : List α) : Result α :=
  let measured := pass f (representatives c domain)
  ⟨reconstruct c measured.output domain, measured.calls⟩

theorem compressedPass_output [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.keep) :
    (compressedPass c f domain).output = run f domain := by
  change reconstruct c (pass f (representatives c domain)).output domain = run f domain
  rw [pass_output]
  exact compressFilter_eq_run c f domain idem respects

theorem compressedPass_calls [BEq α] (c : α → α) (f : CertifiedFilter Good)
    (domain : List α) :
    (compressedPass c f domain).calls = (representatives c domain).length := by
  simp only [compressedPass, pass_calls]

theorem compressedPass_calls_le [BEq α] [LawfulBEq α]
    (c : α → α) (f : CertifiedFilter Good) (domain : List α) :
    (compressedPass c f domain).calls ≤ domain.length := by
  rw [compressedPass_calls]
  exact (representatives_nodup_length c domain).2

end RSA.FiniteCompression
