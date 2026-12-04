import Init

/-!
# Signature atoms of a finite family of Boolean tests

Dom the Developer

An index may represent any prime dividing a squarefree integer. The first
part uses arbitrary index and test types. The arithmetic lemma at the end
identifies the prime supports of a gcd observation.
-/
namespace SignatureAtoms

universe u v
variable {ι : Type u} {τ : Type v}

/-- Reading all tests at an index gives its complete signature. -/
def signature (read : τ → ι → Bool) (tests : List τ) (i : ι) : List Bool :=
  tests.map (fun t => read t i)

/-- A path in the binary refinement tree takes one branch per test. -/
def follows (read : τ → ι → Bool) : List τ → List Bool → ι → Prop
  | [], [], _ => True
  | t::ts, b::bs, i => read t i = b ∧ follows read ts bs i
  | _, _, _ => False

theorem follows_iff_signature (read : τ → ι → Bool)
    (tests : List τ) (path : List Bool) (i : ι) :
    follows read tests path i ↔ signature read tests i = path := by
  induction tests generalizing path with
  | nil => cases path <;> simp [follows, signature]
  | cons t ts ih =>
    cases path with
    | nil => simp [follows, signature]
    | cons b bs =>
      change (read t i = b ∧ follows read ts bs i) ↔ read t i :: signature read ts i = b :: bs
      simp [ih]

theorem same_leaf_iff (read : τ → ι → Bool) (tests : List τ) (i j : ι) :
    (∃ path, follows read tests path i ∧ follows read tests path j) ↔
      signature read tests i = signature read tests j := by
  simp only [follows_iff_signature]
  constructor
  · rintro ⟨path, hi, hj⟩
    exact hi.trans hj.symm
  · intro he
    exact ⟨_, he, rfl⟩

theorem signature_iff_tests (read : τ → ι → Bool) (tests : List τ) (i j : ι) :
    signature read tests i = signature read tests j ↔
      ∀ t ∈ tests, read t i = read t j := by
  induction tests with
  | nil => simp [signature]
  | cons t ts ih =>
    change read t i :: signature read ts i = read t j :: signature read ts j ↔ _
    simp [ih]

inductive Formula (τ : Type v) where
  | top | bot | test (t : τ) | neg (f : Formula τ)
  | both (f g : Formula τ) | either (f g : Formula τ)

def Formula.holds (read : τ → ι → Bool) (i : ι) : Formula τ → Prop
  | .top => True
  | .bot => False
  | .test t => read t i = true
  | .neg f => ¬f.holds read i
  | .both f g => f.holds read i ∧ g.holds read i
  | .either f g => f.holds read i ∨ g.holds read i

def Formula.allowed (p : τ → Prop) : Formula τ → Prop
  | .top | .bot => True
  | .test t => p t
  | .neg f => f.allowed p
  | .both f g | .either f g => f.allowed p ∧ g.allowed p

theorem Formula.weaken (f : Formula τ) {a b : τ → Prop}
    (w : ∀ t, a t → b t) : f.allowed a → f.allowed b := by
  induction f with
  | top | bot => exact id
  | test t => exact w t
  | neg f ih => exact ih
  | both f g ih jh | either f g ih jh =>
    intro h
    exact ⟨ih h.1, jh h.2⟩

/-- No Boolean postprocessing of the named tests splits an equal-signature class. -/
theorem formula_constant (read : τ → ι → Bool) (tests : List τ) {i j : ι}
    (same : signature read tests i = signature read tests j) (f : Formula τ)
    (support : f.allowed (· ∈ tests)) :
    f.holds read i ↔ f.holds read j := by
  have h := (signature_iff_tests read tests i j).mp same
  induction f with
  | top | bot => exact Iff.rfl
  | test t => simp only [Formula.holds, h t support]
  | neg f ih => exact not_congr (ih support)
  | both f g ih jh => exact and_congr (ih support.1) (jh support.2)
  | either f g ih jh => exact or_congr (ih support.1) (jh support.2)

/-- Explicit conjunction of signed literals selecting the class of a given index. -/
def cell (read : τ → ι → Bool) (j : ι) : List τ → Formula τ
  | [] => .top
  | t::ts => .both (if read t j then .test t else .neg (.test t)) (cell read j ts)

theorem cell_allowed (read : τ → ι → Bool) (j : ι) (tests : List τ) :
    (cell read j tests).allowed (· ∈ tests) := by
  induction tests with
  | nil => trivial
  | cons t ts ih =>
    constructor
    · cases read t j <;> simp [Formula.allowed]
    · exact Formula.weaken _ (fun _ => List.mem_cons_of_mem _) ih

theorem cell_exact (read : τ → ι → Bool) (i j : ι) (tests : List τ) :
    (cell read j tests).holds read i ↔ signature read tests i = signature read tests j := by
  induction tests with
  | nil => simp [cell, Formula.holds, signature]
  | cons t ts ih =>
    change (((if read t j then Formula.test t else Formula.neg (.test t)).holds read i) ∧
      (cell read j ts).holds read i) ↔
      read t i :: signature read ts i = read t j :: signature read ts j
    cases hi : read t i <;> cases read t j <;> simp [hi, ih, Formula.holds]

/-- A union of the cells of the listed representatives. -/
def cellUnion (read : τ → ι → Bool) (tests : List τ) : List ι → Formula τ
  | [] => .bot
  | i::is => .either (cell read i tests) (cellUnion read tests is)

theorem cellUnion_allowed (read : τ → ι → Bool) (tests : List τ) (is : List ι) :
    (cellUnion read tests is).allowed (· ∈ tests) := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨cell_allowed read i tests, ih⟩

theorem cellUnion_exact (read : τ → ι → Bool) (tests : List τ) (is : List ι) (i : ι) :
    (cellUnion read tests is).holds read i ↔
      ∃ j ∈ is, signature read tests i = signature read tests j := by
  induction is with
  | nil => simp [cellUnion, Formula.holds]
  | cons j js ih =>
    change (cell read j tests).holds read i ∨ (cellUnion read tests js).holds read i ↔ _
    simp [cell_exact, ih]

/-- On a finite population the Boolean-definable predicates are exactly the unions of
signature cells. The finite list may include duplicates. -/
theorem definable_iff_invariant (read : τ → ι → Bool) (tests : List τ)
    (indices : List ι) (complete : ∀ i, i ∈ indices) (P : ι → Prop) :
    (∃ f : Formula τ, f.allowed (· ∈ tests) ∧ ∀ i, f.holds read i ↔ P i) ↔
    (∀ i j, signature read tests i = signature read tests j → (P i ↔ P j)) := by
  constructor
  · rintro ⟨f, hf, eval⟩ i j same
    exact (eval i).symm.trans ((formula_constant read tests same f hf).trans (eval j))
  · intro inv
    classical
    let reps := indices.filter (fun i => decide (P i))
    refine ⟨cellUnion read tests reps, cellUnion_allowed read tests reps, ?_⟩
    intro i
    rw [cellUnion_exact]
    constructor
    · rintro ⟨j, hj, same⟩
      have hjP : P j := of_decide_eq_true (List.mem_filter.mp hj).2
      exact (inv i j same).mpr hjP
    · intro hi
      exact ⟨i, List.mem_filter.mpr ⟨complete i, decide_eq_true hi⟩, rfl⟩

/-- For a divisor of N, membership in a gcd measurement agrees exactly with
divisibility of the original test residue. -/
theorem gcd_observation {n r : Nat} (hr : r ∣ n) (t : Nat) :
    r ∣ Nat.gcd n t ↔ r ∣ t :=
  ⟨fun h => Nat.dvd_trans h (Nat.gcd_dvd_right n t),
   fun h => Nat.dvd_gcd hr h⟩

/-- Binary gcd refinement of one current block. The true child holds the
divisors seen by the test and the false child holds its complementary factors. -/
def child (c t : Nat) (b : Bool) : Nat :=
  if b then Nat.gcd c t else c / Nat.gcd c t

theorem child_dvd (c t : Nat) (bit : Bool) : child c t bit ∣ c := by
  cases bit with
  | true => exact Nat.gcd_dvd_left c t
  | false =>
    exact ⟨Nat.gcd c t, (Nat.div_mul_cancel (Nat.gcd_dvd_left c t)).symm⟩

/-- The Euclid property used at a prime index follows from the divisor
definition of a natural prime. -/
theorem euclid_of_prime {r : Nat}
    (hp : 1 < r ∧ ∀ d, d ∣ r → d = 1 ∨ d = r) :
    ∀ x y, r ∣ x*y → r ∣ x ∨ r ∣ y := by
  intro x y h
  by_cases h₁ : r ∣ x
  · exact Or.inl h₁
  · have cop : Nat.Coprime r x := by
      rcases hp.2 _ (Nat.gcd_dvd_left r x) with one | full
      · exact one
      · exact False.elim (h₁ (full ▸ Nat.gcd_dvd_right r x))
    exact Or.inr (cop.dvd_of_dvd_mul_left h)

/-- At a prime occurring at most once, the arithmetic and Boolean branches coincide. -/
theorem child_exact {r c : Nat} (euclid : ∀ x y, r ∣ x*y → r ∣ x ∨ r ∣ y)
    (once : ¬ r*r ∣ c) (t : Nat) (bit : Bool) :
    r ∣ child c t bit ↔ r ∣ c ∧ decide (r ∣ t) = bit := by
  let g := Nat.gcd c t
  let d := c/g
  have prod_eq : d*g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c t)
  cases bit with
  | true =>
    change r ∣ Nat.gcd c t ↔ _
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left c t),
                    Nat.dvd_trans h (Nat.gcd_dvd_right c t)⟩,
           fun h => Nat.dvd_gcd h.1 h.2⟩
  | false =>
    change r ∣ d ↔ _
    simp only [decide_eq_false_iff_not]
    constructor
    · intro hd
      have hc := Nat.dvd_trans hd (child_dvd c t false)
      refine ⟨hc, fun ht => once ?_⟩
      rw [← prod_eq]
      exact Nat.mul_dvd_mul hd (Nat.dvd_gcd hc ht)
    · rintro ⟨hc, ht⟩
      have hp : r ∣ d*g := prod_eq ▸ hc
      rcases euclid _ _ hp with hd | hg
      · exact hd
      · exact False.elim (ht (Nat.dvd_trans hg (Nat.gcd_dvd_right c t)))

def bucket (c : Nat) : List (Nat × Bool) → Nat
  | [] => c
  | (t, b)::ts => bucket (child c t b) ts

/-- A concrete N-only gcd walk along any list of prescribed test bits.
For each prime index in a squarefree input the terminal block contains it
exactly when that index's answers match the entire path. -/
theorem bucket_exact {r c : Nat} (hp : 1 < r ∧ ∀ d, d ∣ r → d = 1 ∨ d = r)
    (once : ¬ r*r ∣ c) (path : List (Nat × Bool)) :
    r ∣ bucket c path ↔ r ∣ c ∧ ∀ tb ∈ path, decide (r ∣ tb.1) = tb.2 := by
  induction path generalizing c with
  | nil => simp [bucket]
  | cons tb ts ih =>
    obtain ⟨t,b⟩ := tb
    change r ∣ bucket (child c t b) ts ↔ _
    have hchild : ¬ r*r ∣ child c t b := fun h => once (Nat.dvd_trans h (child_dvd c t b))
    rw [ih hchild, child_exact (euclid_of_prime hp) once]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

end SignatureAtoms
