import Research.BalancedBoxFrontier

/-!
# Exact completion of a residue pair in the balanced box

Author: Dom the Developer

For fixed public residues, the first factor has 24 possible lifts. The
executable search returns the first exact factor pair and the number of lifts
tested. Each test uses integer arithmetic, including division.
-/

namespace Research.BoxCompletion

open Research.BalancedBoxFrontier

/-- The first factor ranges from 8M through 32M−1. -/
def candidates (M a : Int) : List Int :=
  (List.range 24).map fun (j : Nat) => (8 + (j : Int)) * M + a

theorem candidate_count (M a : Int) : (candidates M a).length = 24 := by
  simp [candidates]

private theorem residue_of_member {M a x : Int} (ha : 0 ≤ a) (haM : a < M)
    (h : x ∈ candidates M a) : x % M = a := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt ha haM]

private theorem member_of_lift {M a x : Int} (hM : 0 < M)
    (lo : 8 * M ≤ x) (hi : x < 32 * M) (residue : x % M = a) :
    x ∈ candidates M a := by
  have qlo : 8 ≤ x / M := (Int.le_ediv_iff_mul_le hM).mpr lo
  have qhi : x / M < 32 := Int.ediv_lt_of_lt_mul hM hi
  let j := (x / M - 8).toNat
  have hj : (j : Int) = x / M - 8 := by dsimp [j]; omega
  refine List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
  change (8 + (j : Int)) * M + a = x
  rw [show 8 + (j : Int) = x / M by omega, Int.mul_comm, Int.add_comm, ← residue]
  exact Int.emod_add_mul_ediv x M

private instance (M x y : Int) : Decidable (InBox M x y) := by
  unfold InBox
  infer_instance

private def accepts (N M b x : Int) : Bool :=
  decide (N % x = 0 ∧ InBox M x (N / x) ∧ (N / x) % M = b)

/-- Stop after the first success, counting each predicate invocation. -/
private def scan (test : Int → Bool) : List Int → Nat × Option Int
  | [] => (0, none)
  | x :: xs =>
    if test x then (1, some x)
    else
      let (count, value) := scan test xs
      (count + 1, value)

private theorem scan_spec (test : Int → Bool) (xs : List Int) :
    (scan test xs).2 = xs.find? test ∧ (scan test xs).1 ≤ xs.length ∧
    ((scan test xs).2 = none → (scan test xs).1 = xs.length) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases ht : test x <;> simp_all [scan, List.find?]

/-- Return the number of tests and the first exact pair in this residue class. -/
def complete (N M a b : Int) : Nat × Option (Int × Int) :=
  let (count, found) := scan (accepts N M b) (candidates M a)
  (count, found.map fun x => (x, N / x))

private theorem result_eq (N M a b : Int) :
    (complete N M a b).2 =
      ((candidates M a).find? (accepts N M b)).map (fun x => (x, N / x)) := by
  simp [complete, (scan_spec (accepts N M b) (candidates M a)).1]

theorem tests_le (N M a b : Int) : (complete N M a b).1 ≤ 24 := by
  simpa [complete, candidate_count] using (scan_spec (accepts N M b) (candidates M a)).2.1

theorem tests_of_none {N M a b : Int} (h : (complete N M a b).2 = none) :
    (complete N M a b).1 = 24 := by
  have hn : (scan (accepts N M b) (candidates M a)).2 = none := by
    simpa [complete] using h
  simpa [complete, candidate_count] using (scan_spec (accepts N M b) (candidates M a)).2.2 hn

/-- The outputs satisfy the box and both residues, and multiply to N. -/
theorem sound {N M a b x y : Int} (ha : 0 ≤ a) (haM : a < M)
    (result : (complete N M a b).2 = some (x, y)) :
    Lift M a b x y ∧ x * y = N := by
  rw [result_eq] at result
  obtain ⟨d, hf, heq⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have ok := List.find?_some hf
  simp only [accepts, decide_eq_true_eq] at ok
  obtain ⟨hd, hbox, hb⟩ := ok
  refine ⟨⟨hbox, residue_of_member ha haM (List.mem_of_find?_eq_some hf), hb⟩, ?_⟩
  simpa [hd] using Int.emod_add_mul_ediv N d

/-- Any exact lift makes the search succeed, including when several pairs fit the box. -/
theorem succeeds_iff {N M a b : Int} (hM : 0 < M) (ha : 0 ≤ a) (haM : a < M) :
    (complete N M a b).2.isSome = true ↔ ∃ x y, Lift M a b x y ∧ x * y = N := by
  constructor
  · intro success
    cases hr : (complete N M a b).2 with
    | none => simp [hr] at success
    | some pair => exact ⟨pair.1, pair.2, sound ha haM hr⟩
  · rintro ⟨x, y, ⟨hbox, hxa, hyb⟩, rfl⟩
    have lo := hbox.1
    have hi := hbox.2.1
    have hn : x ≠ 0 := by omega
    have quotient : x * y / x = y := Int.mul_ediv_cancel_left y hn
    have test : accepts (x * y) M b x = true := by
      simpa [accepts, quotient] using And.intro hbox hyb
    rw [result_eq, Option.isSome_map]
    exact List.find?_isSome.mpr ⟨x, member_of_lift hM lo hi hxa, test⟩

open ReverseRoutes.Structure

/-- The scale is determined by the input bit length. The first residue is fixed at one. -/
def oneResidue (n : Nat) : Nat × Option (Int × Int) :=
  let M := modulus (branchExponent n + 1)
  complete n M 1 ((n : Int) % M)

theorem oneResidue_tests_le (n : Nat) : (oneResidue n).1 ≤ 24 :=
  tests_le _ _ _ _

/-- On this promised family the N-only wrapper finds an exact factor pair. -/
theorem oneResidue_finds {n : Nat} {p q : Int} (hn : 1024 ≤ n)
    (hp : 0 < p) (order : p ≤ q) (balanced : q ≤ 2 * p)
    (prod : p * q = (n : Int)) (residue : p % modulus (branchExponent n + 1) = 1) :
    ∃ x y : Int, (oneResidue n).2 = some (x, y) ∧
      InBox (modulus (branchExponent n + 1)) x y ∧ x * y = (n : Int) := by
  let M := modulus (branchExponent n + 1)
  have hM : 0 < M := modulus_pos _
  have hM1 : 1 < M := by
    have h := modulus_pos (branchExponent n)
    simpa [M, modulus, Int.pow_succ] using (show 1 < modulus (branchExponent n) * 2 by omega)
  have hw := window_at_branchExponent n hn
  have box : InBox M p q := factors_in_box hM hp order balanced (prod ▸ hw)
  have r : p % M = 1 := residue
  have rq : q % M = (n : Int) % M := by
    rw [← prod, Int.mul_emod, r, Int.one_mul, Int.emod_emod]
  have found : (oneResidue n).2.isSome = true :=
    (succeeds_iff hM (by decide : (0 : Int) ≤ 1) hM1).mpr ⟨p, q, ⟨box, r, rq⟩, prod⟩
  cases result : (oneResidue n).2 with
  | none => simp [result] at found
  | some pair =>
    have cert := sound (by decide : (0 : Int) ≤ 1) hM1 (N := n) (b := (n : Int) % M) result
    exact ⟨pair.1, pair.2, rfl, cert.1.1, cert.2⟩

example : oneResidue 528787471 = (11, some (18433, 28687)) := by decide

example : complete 1022117 32 17 21 = (24, some (1009, 1013)) := by decide
example : complete 1022117 32 1 5 = (24, none) := by decide

section
set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

/-- Reproducible 4,335-bit promised instance. Only the product enters the search. -/
theorem example_4335_bits :
    let p : Nat := 17 * 2 ^ 2163 + 1
    let q : Nat := 1114877 * 2 ^ 2147 + 1
    (p * q).log2 + 1 = 4335 ∧
      oneResidue (p * q) = (10, some ((p : Int), (q : Int))) := by decide

/-- A balanced semiprime of the same length outside the residue-one promise. -/
theorem control_4335_bits :
    let q : Nat := 1114877 * 2 ^ 2147 + 1
    let s : Nat := 1115985 * 2 ^ 2147 + 1
    (q * s).log2 + 1 = 4335 ∧ oneResidue (q * s) = (24, none) := by decide

end
end Research.BoxCompletion

#print axioms Research.BoxCompletion.tests_le
#print axioms Research.BoxCompletion.tests_of_none
#print axioms Research.BoxCompletion.sound
#print axioms Research.BoxCompletion.succeeds_iff
#print axioms Research.BoxCompletion.oneResidue_finds

#print axioms Research.BoxCompletion.example_4335_bits
#print axioms Research.BoxCompletion.control_4335_bits
