import RSA.GeneralizedSieve

/-!
# What observation-dependent tests can distinguish

A test respects an observation when it is constant on every fibre of that
observation. Such tests cannot distinguish two candidates with the same
observation. Appending a deterministic function of an existing observation
does not refine its fibres.

These are conditional statements about the specified observation model. They
are not computational lower bounds. A derived value can be useful to compute
even when it adds no mathematical information. A test that also examines the
candidate in another way need not respect the proposed observation at all.
In particular, this module asserts no hardness result for integer factoring.
-/

namespace RSA.ObservationFibres

open RSA.GeneralizedSieve

universe u v w z

variable {α : Type u} {κ : Type v} {β : Type w} {μ : Type z}

/-- Constancy of a Boolean test on the fibres of a chosen observation. -/
def Respects (observe : α → κ) (test : α → Bool) : Prop :=
  ∀ x y, observe x = observe y → test x = test y

/-- A finer observation can distinguish at least as many pairs as a coarser one. -/
def Refines (finer : α → κ) (coarser : α → β) : Prop :=
  ∀ x y, finer x = finer y → coarser x = coarser y

theorem composed_test_respects (observe : α → κ) (test : κ → Bool) :
    Respects observe (fun x => test (observe x)) := by
  intro x y same
  exact congrArg test same

theorem respects_and (observe : α → κ) (left right : α → Bool)
    (hl : Respects observe left) (hr : Respects observe right) :
    Respects observe (fun x => left x && right x) := by
  intro x y same
  change (left x && right x) = (left y && right y)
  rw [hl x y same, hr x y same]

theorem refines_refl (observe : α → κ) : Refines observe observe :=
  fun _ _ same => same

theorem refines_trans (first : α → κ) (second : α → β) (third : α → μ)
    (hfirst : Refines first second) (hsecond : Refines second third) :
    Refines first third :=
  fun x y same => hsecond x y (hfirst x y same)

theorem respects_of_refines (finer : α → κ) (coarser : α → β)
    (test : α → Bool) (refinement : Refines finer coarser)
    (respects : Respects coarser test) : Respects finer test :=
  fun x y same => respects x y (refinement x y same)

/-- The old observation is retained alongside a value derived solely from it. -/
def augment (observe : α → κ) (derive : κ → β) (x : α) : κ × β :=
  (observe x, derive (observe x))

theorem augmented_same_fibre_iff (observe : α → κ) (derive : κ → β) (x y : α) :
    augment observe derive x = augment observe derive y ↔ observe x = observe y := by
  constructor
  · exact congrArg Prod.fst
  · intro same
    simp [augment, same]

theorem augment_refines_original (observe : α → κ) (derive : κ → β) :
    Refines (augment observe derive) observe :=
  fun x y same => (augmented_same_fibre_iff observe derive x y).mp same

theorem original_refines_augment (observe : α → κ) (derive : κ → β) :
    Refines observe (augment observe derive) :=
  fun x y same => (augmented_same_fibre_iff observe derive x y).mpr same

theorem respects_augment_iff (observe : α → κ) (derive : κ → β)
    (test : α → Bool) :
    Respects (augment observe derive) test ↔ Respects observe test := by
  constructor
  · exact respects_of_refines observe (augment observe derive) test
      (original_refines_augment observe derive)
  · exact respects_of_refines (augment observe derive) observe test
      (augment_refines_original observe derive)

variable {Good : α → Prop}

theorem allFilters_respects (observe : α → κ)
    (filters : List (CertifiedFilter Good))
    (respects : ∀ f, f ∈ filters → Respects observe f.keep) :
    Respects observe (allFilters filters).keep := by
  intro x y same
  apply Bool.eq_iff_iff.mpr
  simp only [allFilters_accepts]
  constructor
  · intro hx f hf
    rw [← respects f hf x y same]
    exact hx f hf
  · intro hy f hf
    rw [respects f hf x y same]
    exact hy f hf

/-- Two listed candidates in one observation fibre survive together. -/
theorem same_fibre_membership_iff (observe : α → κ) (f : CertifiedFilter Good)
    (respects : Respects observe f.keep) (candidates : List α) (x y : α)
    (hx : x ∈ candidates) (hy : y ∈ candidates) (same : observe x = observe y) :
    x ∈ run f candidates ↔ y ∈ run f candidates := by
  simp only [mem_run, hx, hy, true_and]
  rw [respects x y same]

/-- A genuine solution forces every listed candidate in the same fibre to pass. -/
theorem alias_of_solution_survives (observe : α → κ) (f : CertifiedFilter Good)
    (respects : Respects observe f.keep) (candidates : List α) (x y : α)
    (good : Good x) (hy : y ∈ candidates) (same : observe x = observe y) :
    y ∈ run f candidates := by
  apply (mem_run f candidates y).mpr
  constructor
  · exact hy
  · rw [← respects x y same]
    exact f.preserves x good

/-- A fibre containing both labels prevents exact separation in this model. -/
theorem bad_alias_prevents_separation (observe : α → κ)
    (f : CertifiedFilter Good) (respects : Respects observe f.keep)
    (candidates : List α) (x y : α) (good : Good x) (bad : ¬ Good y)
    (hy : y ∈ candidates) (same : observe x = observe y) :
    ¬ SeparatingOn f candidates := by
  intro separating
  have accepted := alias_of_solution_survives observe f respects candidates x y
    good hy same
  exact bad (separating y hy ((mem_run f candidates y).mp accepted).2)

/-- A solution-preserving test constant across all candidates cannot reject any
candidate when at least one solution exists. This is a restricted test model. -/
theorem constant_observation_keeps_all (f : CertifiedFilter Good)
    (respects : Respects (fun _ : α => ()) f.keep) (existsGood : ∃ x, Good x) :
    ∀ y, f.keep y = true := by
  rcases existsGood with ⟨x, good⟩
  intro y
  rw [← respects x y rfl]
  exact f.preserves x good

theorem constant_observation_run_identity (f : CertifiedFilter Good)
    (respects : Respects (fun _ : α => ()) f.keep) (existsGood : ∃ x, Good x)
    (candidates : List α) : run f candidates = candidates := by
  have h := constant_observation_keeps_all f respects existsGood
  simp [run, h]

end RSA.ObservationFibres
