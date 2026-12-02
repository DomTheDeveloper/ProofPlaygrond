module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact periodic counts, CRT, and certified endpoint hulls.
Authored by Dom the Developer. No efficient localization oracle is assumed. -/
namespace PNRecovery.Residues
open Finset

def prefixCount (M : ℕ) (R : Finset ℕ) (X : ℕ) : ℕ :=
  ((range X).filter fun n => n % M ∈ R).card

def prefixFormula (M : ℕ) (R : Finset ℕ) (X : ℕ) : ℕ :=
  (X / M) * R.card + (R.filter fun r => r < X % M).card

/-- Exact quotient/remainder/rank count for arbitrary canonical residues. -/
theorem prefix_count_eq (M X : ℕ) (R : Finset ℕ) (hM : 0 < M)
    (hR : ∀ r ∈ R, r < M) :
    prefixCount M R X = prefixFormula M R X := by
  unfold prefixCount prefixFormula
  rw [← sum_card_fiberwise_eq_card_filter (range X) R (fun n => n % M)]
  have single (r : ℕ) (hr : r ∈ R) :
      ((range X).filter fun n => n % M = r).card =
        X / M + if r < X % M then 1 else 0 := by
    have e := Nat.count_modEq_card X hM r
    rw [Nat.count_eq_card_filter_range] at e
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hR r hr)] using e
  rw [Finset.sum_congr rfl single, Finset.sum_add_distrib]
  simp [← Finset.card_filter, Nat.mul_comm]

/-- Exact inclusive prefix formula F(X). -/
theorem inclusive_prefix_count (M X : ℕ) (R : Finset ℕ) (hM : 0 < M)
    (hR : ∀ r ∈ R, r < M) :
    prefixCount M R (X + 1) =
      (X / M) * R.card + (R.filter fun r => r ≤ X % M).card := by
  have step : prefixCount M R (X + 1) =
      prefixCount M R X + if X % M ∈ R then 1 else 0 := by
    by_cases h : X % M ∈ R
    · simp [prefixCount, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
    · simp [prefixCount, Finset.range_add_one, Finset.filter_insert, h]
  have rank : (R.filter fun r => r ≤ X % M).card =
      (R.filter fun r => r < X % M).card + if X % M ∈ R then 1 else 0 := by
    rw [Finset.card_filter]
    calc
      (∑ r ∈ R, if r ≤ X % M then 1 else 0) =
          ∑ r ∈ R, ((if r < X % M then 1 else 0) +
            (if r = X % M then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro r hr
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.card_filter]
  rw [step, prefix_count_eq M X R hM hR, rank]
  unfold prefixFormula
  omega

def intervalCount (M : ℕ) (R : Finset ℕ) (L U : ℕ) : ℕ :=
  ((Ico L U).filter fun n => n % M ∈ R).card

theorem interval_count_eq_sub (M L U : ℕ) (R : Finset ℕ) (hLU : L ≤ U) :
    intervalCount M R L U = prefixCount M R U - prefixCount M R L := by
  unfold intervalCount prefixCount
  have partition : ((range U).filter fun n => n % M ∈ R) =
      ((range L).filter fun n => n % M ∈ R) ∪
        ((Ico L U).filter fun n => n % M ∈ R) := by
    ext n
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    by_cases h : n % M ∈ R
    · simp [h]; omega
    · simp [h]
  have hd : Disjoint ((range L).filter fun n => n % M ∈ R)
      ((Ico L U).filter fun n => n % M ∈ R) := by
    simp only [Finset.disjoint_left, mem_filter, mem_range, mem_Ico]
    omega
  rw [partition, card_union_of_disjoint hd]
  omega

theorem closed_interval_count (M L U : ℕ) (R : Finset ℕ) (hM : 0 < M)
    (hR : ∀ r ∈ R, r < M) (hLU : L ≤ U + 1) :
    ((Icc L U).filter fun n => n % M ∈ R).card =
      prefixFormula M R (U + 1) - prefixFormula M R L := by
  have h := interval_count_eq_sub M L (U + 1) R hLU
  rw [prefix_count_eq M (U + 1) R hM hR, prefix_count_eq M L R hM hR] at h
  have eq : Ico L (U + 1) = Icc L U := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  simpa [intervalCount, eq] using h

/-- CRT extension from an inverse certificate. -/
def crtExtend (r m a ell inv : ℤ) : ℤ :=
  r + m * (((a - r) * inv) % ell)

theorem crt_preserves_old (r m a ell inv : ℤ) :
    crtExtend r m a ell inv % m = r % m := by
  simp [crtExtend, Int.add_emod, Int.mul_emod]

theorem crt_preserves_new (r m a ell inv : ℤ)
    (hinv : (m * inv) % ell = 1 % ell) :
    crtExtend r m a ell inv % ell = a % ell := by
  change Int.ModEq ell (crtExtend r m a ell inv) a
  have hi : Int.ModEq ell (m * inv) 1 := hinv
  calc
    crtExtend r m a ell inv ≡ r + m * ((a - r) * inv) [ZMOD ell] :=
      ((Int.mod_modEq ((a - r) * inv) ell).mul_left m).add_left r
    _ = r + (a - r) * (m * inv) := by ring
    _ ≡ r + (a - r) * 1 [ZMOD ell] := (hi.mul_left (a - r)).add_left r
    _ = a := by ring

/-- Completeness, not merely preservation of congruences. -/
theorem crt_complete (r m a ell inv x : ℤ)
    (hcop : m.natAbs.Coprime ell.natAbs)
    (hinv : (m * inv) % ell = 1 % ell) :
    x % (m * ell) = crtExtend r m a ell inv % (m * ell) ↔
      x % m = r % m ∧ x % ell = a % ell := by
  change Int.ModEq (m * ell) x (crtExtend r m a ell inv) ↔ _
  rw [← Int.modEq_and_modEq_iff_modEq_mul hcop]
  simp only [Int.ModEq, crt_preserves_old, crt_preserves_new r m a ell inv hinv]

theorem gcdA_inverse (m ell : ℕ) (hcop : m.Coprime ell) :
    ((m : ℤ) * Nat.gcdA m ell) % ell = (1 : ℤ) % ell := by
  have h := Int.gcd_a_modEq m ell
  simpa only [hcop.gcd_eq_one, Nat.cast_one, Int.ModEq] using h

theorem crt_bounds (r m a ell inv : ℤ) (hm : 0 < m) (hl : 0 < ell)
    (hr0 : 0 ≤ r) (hrm : r < m) :
    0 ≤ crtExtend r m a ell inv ∧ crtExtend r m a ell inv < m * ell := by
  have hk0 := Int.emod_nonneg ((a - r) * inv) (ne_of_gt hl)
  have hkl := Int.emod_lt_of_pos ((a - r) * inv) hl
  have hp := mul_nonneg hm.le hk0
  have hu := mul_le_mul_of_nonneg_left (show ((a - r) * inv) % ell ≤ ell - 1 by omega) hm.le
  unfold crtExtend
  constructor <;> nlinarith

def nextRepresentative (M r L : ℤ) : ℤ := L + (r - L) % M
def prevRepresentative (M r U : ℤ) : ℤ := U - (U - r) % M

theorem next_bounds (M r L : ℤ) (hM : 0 < M) :
    L ≤ nextRepresentative M r L ∧ nextRepresentative M r L < L + M := by
  have h0 := Int.emod_nonneg (r - L) (ne_of_gt hM)
  have h1 := Int.emod_lt_of_pos (r - L) hM
  unfold nextRepresentative
  omega

theorem prev_bounds (M r U : ℤ) (hM : 0 < M) :
    U - M < prevRepresentative M r U ∧ prevRepresentative M r U ≤ U := by
  have h0 := Int.emod_nonneg (U - r) (ne_of_gt hM)
  have h1 := Int.emod_lt_of_pos (U - r) hM
  unfold prevRepresentative
  omega

theorem next_residue (M r L : ℤ) : nextRepresentative M r L % M = r % M := by
  change Int.ModEq M (L + (r - L) % M) r
  have h := (Int.mod_modEq (r - L) M).add_left L
  have e : L + (r - L) = r := by ring
  rw [e] at h
  exact h

theorem prev_residue (M r U : ℤ) : prevRepresentative M r U % M = r % M := by
  change Int.ModEq M (U - (U - r) % M) r
  have h := (Int.mod_modEq (U - r) M).sub_left U
  have e : U - (U - r) = r := by ring
  rw [e] at h
  exact h

theorem next_is_least (M r L x : ℤ) (hM : 0 < M)
    (hx : L ≤ x) (hres : x % M = r % M) :
    nextRepresentative M r L ≤ x := by
  have he : (x - L) % M = (r - L) % M := by simp [Int.sub_emod, hres]
  have hd := Int.ediv_nonneg (show 0 ≤ x - L by omega) hM.le
  have hp := mul_nonneg hM.le hd
  have decomp := Int.emod_add_mul_ediv (x - L) M
  rw [he] at decomp
  unfold nextRepresentative
  omega

theorem prev_is_greatest (M r U x : ℤ) (hM : 0 < M)
    (hx : x ≤ U) (hres : x % M = r % M) :
    x ≤ prevRepresentative M r U := by
  have he : (U - x) % M = (U - r) % M := by simp [Int.sub_emod, hres]
  have hd := Int.ediv_nonneg (show 0 ≤ U - x by omega) hM.le
  have hp := mul_nonneg hM.le hd
  have decomp := Int.emod_add_mul_ediv (U - x) M
  rw [he] at decomp
  unfold prevRepresentative
  omega

theorem periodic_near_endpoints (M L U : ℤ) (R : Finset ℤ)
    (hM : 0 < M) (hwidth : M ≤ U - L + 1)
    (hne : R.Nonempty) (hR : ∀ r ∈ R, 0 ≤ r ∧ r < M) :
    (∃ x, L ≤ x ∧ x ≤ U ∧ x < L + M ∧ x % M ∈ R) ∧
    (∃ x, L ≤ x ∧ x ≤ U ∧ U - M < x ∧ x % M ∈ R) := by
  obtain ⟨r, hr⟩ := hne
  have re : r % M = r := Int.emod_eq_of_lt (hR r hr).1 (hR r hr).2
  have nb := next_bounds M r L hM
  have pb := prev_bounds M r U hM
  constructor
  · refine ⟨nextRepresentative M r L, nb.1, ?_, nb.2, ?_⟩
    · omega
    · rw [next_residue, re]; exact hr
  · refine ⟨prevRepresentative M r U, ?_, pb.2, pb.1, ?_⟩
    · omega
    · rw [prev_residue, re]; exact hr

/-- Obstruction for the extremal-survivor hull, not a general factoring lower bound. -/
theorem periodic_hull_width (M L U first last : ℤ) (R : Finset ℤ)
    (hM : 0 < M) (hwidth : M ≤ U - L + 1)
    (hne : R.Nonempty) (hR : ∀ r ∈ R, 0 ≤ r ∧ r < M)
    (hfirst : ∀ x, L ≤ x → x ≤ U → x % M ∈ R → first ≤ x)
    (hlast : ∀ x, L ≤ x → x ≤ U → x % M ∈ R → x ≤ last) :
    U - L - 2 * M < last - first := by
  obtain ⟨⟨x, hxL, hxU, hxM, hxR⟩, ⟨y, hyL, hyU, hyM, hyR⟩⟩ :=
    periodic_near_endpoints M L U R hM hwidth hne hR
  have hxf := hfirst x hxL hxU hxR
  have hyl := hlast y hyL hyU hyR
  omega

theorem endpoint_hull_certificate (s first last t : ℤ)
    (hlo : first ≤ t) (hhi : t ≤ last) :
    |(s + first + last) - (s + 2 * t)| ≤ last - first := by
  rw [abs_le]
  constructor <;> omega

theorem endpoint_singleton (s r t : ℤ) (hlo : r ≤ t) (hhi : t ≤ r) :
    s + r + r = s + 2 * t := by omega

theorem first_survivor_counterexample :
    (180 : ℤ) + 2 * 9 = 198 ∧ 180 + 2 * 51 = 282 ∧
    |((180 : ℤ) + 2 * 9) - (180 + 2 * 51)| = 84 ∧
    |((180 : ℤ) + 9 + 51) - (180 + 2 * 51)| = 42 := by norm_num

theorem midpoint_example :
    (180 : ℤ) + 9 + 51 = 240 ∧ 51 - 9 = 42 ∧
    ∀ t : ℤ, 9 ≤ t → t ≤ 51 → |240 - (180 + 2 * t)| ≤ 42 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t hlo hhi
  simpa using endpoint_hull_certificate 180 9 51 t hlo hhi

end PNRecovery.Residues
