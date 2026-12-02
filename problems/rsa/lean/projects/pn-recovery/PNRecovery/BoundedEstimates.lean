module

public import PNRecovery.Brackets
public import PNRecovery.Residues
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Exact bounded residue certificates from the calculation study.
The filter is defined from N and candidate t; no survivor lists are supplied
as hypotheses. Authored by Dom the Developer. -/
namespace PNRecovery.BoundedEstimates
open PNRecovery.Brackets

def halfGapResidues : ℕ → List ℕ
  | 1 => [0]
  | 5 => [2, 10]
  | 7 => [3, 9]
  | 11 => [1, 5, 7, 11]
  | 13 => [6]
  | 17 => [4, 8]
  | 19 => [3, 9]
  | 23 => [1, 5, 7, 11]
  | _ => []

/-- The actual modular square condition, with a finite canonical witness. -/
def SquareResidue (N t m : ℕ) : Prop :=
  ∃ w : Fin m, w.val^2 % m = (N + t^2) % m

instance (N t m : ℕ) : Decidable (SquareResidue N t m) := by
  unfold SquareResidue
  infer_instance

/-- All of the reported fixed-modulus necessary conditions. -/
def Admissible (N t : ℕ) : Prop :=
  t % 12 ∈ halfGapResidues (N % 24) ∧
  SquareResidue N t 5 ∧ SquareResidue N t 7 ∧
  SquareResidue N t 11 ∧ SquareResidue N t 13

instance (N t : ℕ) : Decidable (Admissible N t) := by
  unfold Admissible
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem half_gap_table : ∀ t y : Fin 24,
    let n := (y.val^2 % 24 + 24 - t.val^2 % 24) % 24
    n.Coprime 6 → t.val % 12 ∈ halfGapResidues n := by decide

private theorem coprime_mod24 {N : ℕ} (h : N.Coprime 6) : (N % 24).Coprime 6 := by
  change Nat.gcd (N % 24) 6 = 1
  calc
    _ = Nat.gcd 6 (N % 24) := Nat.gcd_comm _ _
    _ = Nat.gcd ((N % 24) % 6) 6 := Nat.gcd_rec _ _
    _ = Nat.gcd (N % 6) 6 := by congr 1; omega
    _ = Nat.gcd 6 N := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd N 6 := Nat.gcd_comm _ _
    _ = 1 := h

/-- The half-gap residue table follows from the full integer square equation. -/
theorem half_gap_necessary {N t y : ℕ} (hcop : N.Coprime 6)
    (heq : y^2 = N + t^2) : t % 12 ∈ halfGapResidues (N % 24) := by
  let tr : Fin 24 := ⟨t % 24, Nat.mod_lt _ (by decide)⟩
  let yr : Fin 24 := ⟨y % 24, Nat.mod_lt _ (by decide)⟩
  let nr := ((y % 24)^2 % 24 + 24 - (t % 24)^2 % 24) % 24
  have hm : Nat.ModEq 24 ((N % 24) + (t % 24)^2) ((y % 24)^2) := by
    have h₁ := (Nat.mod_modEq N 24).add (Nat.ModEq.pow 2 (Nat.mod_modEq t 24))
    have h₂ : Nat.ModEq 24 (N + t^2) (y^2) := by rw [heq]
    exact h₁.trans (h₂.trans (Nat.ModEq.pow 2 (Nat.mod_modEq y 24)).symm)
  have hn : nr = N % 24 := by
    change ((N % 24) + (t % 24)^2) % 24 = ((y % 24)^2) % 24 at hm
    have ha : ((N % 24) + ((t % 24)^2 % 24)) % 24 = ((y % 24)^2) % 24 := by
      simpa only [Nat.add_mod, Nat.mod_mod] using hm
    dsimp [nr]
    omega
  have ht : (t % 24) % 12 = t % 12 := by omega
  have h := half_gap_table tr yr
  change nr.Coprime 6 → (t % 24) % 12 ∈ halfGapResidues nr at h
  rw [hn, ht] at h
  exact h (coprime_mod24 hcop)

theorem square_residue_necessary {N t y m : ℕ} (hm : 0 < m)
    (heq : y^2 = N + t^2) : SquareResidue N t m := by
  refine ⟨⟨y % m, Nat.mod_lt _ hm⟩, ?_⟩
  have h := Nat.ModEq.pow 2 (Nat.mod_modEq y m)
  change (y % m)^2 % m = (N + t^2) % m
  rw [← heq]
  exact h

/-- Every true half-gap survives the actual implemented predicates. -/
theorem admissible_necessary {N t y : ℕ} (hcop : N.Coprime 6)
    (heq : y^2 = N + t^2) : Admissible N t := by
  exact ⟨half_gap_necessary hcop heq,
    square_residue_necessary (by decide) heq,
    square_residue_necessary (by decide) heq,
    square_residue_necessary (by decide) heq,
    square_residue_necessary (by decide) heq⟩

/-- The increasing list obtained by checking the actual predicates in [L,U]. -/
def survivors (N L U : ℕ) : List ℕ :=
  (List.range' L (U + 1 - L)).filter fun t => decide (Admissible N t)

theorem mem_survivors {N L U t : ℕ} (hLU : L ≤ U + 1) :
    t ∈ survivors N L U ↔ L ≤ t ∧ t ≤ U ∧ Admissible N t := by
  simp only [survivors, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, ha⟩
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp hr
    refine ⟨by omega, by omega, ha⟩
  · rintro ⟨hl, hu, ha⟩
    refine ⟨List.mem_range'.mpr ⟨t - L, by omega, by omega⟩, ha⟩

theorem true_point_survives {N L U t y : ℕ} (hcop : N.Coprime 6)
    (heq : y^2 = N + t^2) (hlo : L ≤ t) (hhi : t ≤ U) :
    t ∈ survivors N L U := by
  exact (mem_survivors (by omega)).mpr ⟨hlo, hhi, admissible_necessary hcop heq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem survivors_37399 : survivors 37399 16 51 = [51] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem survivors_32743 : survivors 32743 5 61 = [9, 51] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem survivors_36391 : survivors 36391 10 53 = [33, 45] := by decide

/-- The singleton survivor gives the exact point and factor pair under the
stated smaller-factor bound. -/
theorem unique_37399 {y t : ℕ} (heq : y^2 = 37399 + t^2)
    (ha : 147 ≤ y - t) :
    t = 51 ∧ y = 200 ∧ y + t = 251 ∧ y - t = 149 ∧
      Nat.sqrt 37399 + 2 * t = 295 := by
  have hb := initial_bracket (a := 147) (by decide) ha (by norm_num [square_root_values.1]) heq
  rw [bracket_values_37399.1, bracket_values_37399.2] at hb
  have hm := true_point_survives (N := 37399) (by decide) heq hb.1 hb.2
  rw [survivors_37399] at hm
  have ht : t = 51 := by simpa using hm
  have hy2 : y^2 = 200^2 := by rw [ht] at heq; norm_num at heq ⊢; exact heq
  have hy : y = 200 := by
    have h := congrArg Nat.sqrt hy2
    simpa only [Nat.sqrt_eq'] using h
  subst y
  subst t
  norm_num [square_root_values.1]

/-- The two non-singleton examples yield a genuine a priori endpoint radius. -/
theorem certificate_32743 {y t : ℕ} (heq : y^2 = 32743 + t^2)
    (ha : 129 ≤ y - t) :
    (t = 9 ∨ t = 51) ∧ |(240 : ℤ) - (180 + 2 * (t : ℤ))| ≤ 42 := by
  have hb := initial_bracket (a := 129) (by decide) ha (by norm_num [square_root_values.2.1]) heq
  rw [bracket_values_32743.1, bracket_values_32743.2] at hb
  have hm := true_point_survives (N := 32743) (by decide) heq hb.1 hb.2
  rw [survivors_32743] at hm
  have hs : t = 9 ∨ t = 51 := by simpa using hm
  refine ⟨hs, ?_⟩
  rcases hs with rfl | rfl <;> norm_num

theorem certificate_36391 {y t : ℕ} (heq : y^2 = 36391 + t^2)
    (ha : 143 ≤ y - t) :
    (t = 33 ∨ t = 45) ∧ |(268 : ℤ) - (190 + 2 * (t : ℤ))| ≤ 12 := by
  have hb := initial_bracket (a := 143) (by decide) ha (by norm_num [square_root_values.2.2]) heq
  rw [bracket_values_36391.1, bracket_values_36391.2] at hb
  have hm := true_point_survives (N := 36391) (by decide) heq hb.1 hb.2
  rw [survivors_36391] at hm
  have hs : t = 33 ∨ t = 45 := by simpa using hm
  refine ⟨hs, ?_⟩
  rcases hs with rfl | rfl <;> norm_num

end PNRecovery.BoundedEstimates
