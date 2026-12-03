import Research.PnFirstJump
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Exact homogeneous recurrence order of the PN orbit

By Dom the Developer. The translates are functions on the cyclic group of
outer-orbit positions. Independence and the order bound are over the rationals.
-/
namespace PnScaling

noncomputable def cyclicPN (p q : ℕ) (s : ZMod (outerLength p q)) : ℚ :=
  (outerEmbed p q s.val : ℚ)

theorem cyclicPN_natCast {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (t : ℕ) :
    cyclicPN p q (t : ZMod (outerLength p q)) = (orbit (p*q) t : ℚ) := by
  unfold cyclicPN
  rw [ZMod.val_natCast, orbit_closed_form hp hq hqp]

/-- The jump at q and the wrap at zero are the exceptions to the ordinary increment. -/
theorem cyclicPN_forward_difference {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (s : ZMod (outerLength p q)) :
    cyclicPN p q (s+1) - cyclicPN p q s =
      1 + (if s+1 = (q : ZMod (outerLength p q)) then ((p-q : ℕ) : ℚ) else 0) -
        (if s+1 = 0 then ((p*q : ℕ) : ℚ) else 0) := by
  let L := outerLength p q
  letI : NeZero (outerLength p q) := ⟨(outerLength_pos hp hq hqp).ne'⟩
  have hqL : q < L := outerLength_gt_q hp hq hqp
  have hqpos := hq.pos
  have hsum : L + (p-q) = p*q := Nat.sub_add_cancel
    (le_trans (Nat.sub_le p q) (Nat.le_mul_of_pos_right p hq.pos))
  have hs : s.val < L := ZMod.val_lt s
  have hqv : (q : ZMod (outerLength p q)).val = q := ZMod.val_natCast_of_lt hqL
  have h1 : (1 : ZMod (outerLength p q)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (lt_trans hq.one_lt hqL)]
  have next : (s+1).val = (s.val+1)%L := by rw [ZMod.val_add, h1]
  have qiff : s+1 = (q : ZMod (outerLength p q)) ↔ (s+1).val = q := by
    constructor
    · intro h
      rw [h, hqv]
    · intro h
      exact ZMod.val_injective _ (h.trans hqv.symm)
  have hn : outerEmbed p q (s+1).val + (if (s+1).val = 0 then p*q else 0) =
      outerEmbed p q s.val + 1 + (if (s+1).val = q then p-q else 0) := by
    by_cases h : s.val+1 = L
    · have hv : (s+1).val = 0 := by rw [next, h, Nat.mod_self]
      rw [hv]
      unfold outerEmbed
      split_ifs <;> omega
    · have hv : (s+1).val = s.val+1 := by rw [next, Nat.mod_eq_of_lt (by omega)]
      rw [hv]
      unfold outerEmbed
      split_ifs <;> omega
  have hr : (outerEmbed p q (s+1).val : ℚ) + ((if (s+1).val = 0 then p*q else 0 : ℕ) : ℚ) =
      (outerEmbed p q s.val : ℚ) + 1 + ((if (s+1).val = q then p-q else 0 : ℕ) : ℚ) := by
    exact_mod_cast hn
  rw [qiff, ← ZMod.val_eq_zero (s+1)]
  unfold cyclicPN
  by_cases a : (s+1).val = q <;> by_cases b : (s+1).val = 0 <;>
    simp [a, b] at hr ⊢ <;> linarith

theorem cyclicPN_sum_pos {p q : ℕ} [NeZero (outerLength p q)]
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    0 < ∑ s : ZMod (outerLength p q), cyclicPN p q s := by
  classical
  have h1L := lt_trans hq.one_lt (outerLength_gt_q hp hq hqp)
  have atOne : cyclicPN p q 1 = 1 := by
    simp [cyclicPN, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1L, outerEmbed, hq.one_lt]
  have hle : cyclicPN p q 1 ≤ ∑ s : ZMod (outerLength p q), cyclicPN p q s :=
    Finset.single_le_sum (f := cyclicPN p q) (fun i _ => by unfold cyclicPN; positivity)
      (Finset.mem_univ 1)
  rw [atOne] at hle
  linarith

/-- Differencing a relation leaves two shifted coefficients. Their maximum
and minimum coincide because the larger jump dominates the smaller one. -/
private theorem independent_of_two_jumps {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G → ℚ) (step marker wrap : G) (d N : ℚ) (hd : 0 ≤ d) (hN : d < N)
    (mass : (∑ i : G, x i) ≠ 0)
    (diff : ∀ s, x (s+step) - x s = 1 + (if s+step = marker then d else 0) -
      (if s+step = wrap then N else 0)) :
    LinearIndependent ℚ (fun i : G => fun n : G => x (n+i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hrel
  have rel (n : G) : (∑ i : G, c i * x (n+i)) = 0 := by
    have hn := congrFun hrel n
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hn
  have collapse (n a : G) (z : ℚ) :
      (∑ i : G, c i * (if n+i+step = a then z else 0)) = c (a-(n+step)) * z := by
    have key (i : G) : n+i+step = a ↔ i = a-(n+step) := by
      rw [eq_sub_iff_add_eq, show n+i+step = i+(n+step) by abel]
    simp_rw [key] <;> simp [mul_ite]
  have row (i : G) : N * c i = (∑ j : G, c j) + d * c (marker-wrap+i) := by
    let n := wrap-i-step
    have h : (∑ j : G, c j * (x (n+step+j) - x (n+j))) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, rel, sub_self]
    have each (j : G) : c j * (x (n+step+j) - x (n+j)) =
        c j + c j * (if n+j+step = marker then d else 0) -
          c j * (if n+j+step = wrap then N else 0) := by
      rw [show n+step+j = n+j+step by abel, diff]
      ring
    simp_rw [each] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, collapse] at h
    have hw : wrap-(n+step) = i := by dsimp [n]; abel
    have hm : marker-(n+step) = marker-wrap+i := by dsimp [n]; abel
    rw [hw, hm] at h
    linear_combination -h
  obtain ⟨hi, _, hmax⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  obtain ⟨lo, _, hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have flat : c hi = c lo := by
    by_contra neq
    have lohi := hmin hi (Finset.mem_univ _)
    have pos : 0 < c hi - c lo := sub_pos.mpr (lt_of_le_of_ne lohi (Ne.symm neq))
    have a := mul_nonneg hd (sub_nonneg.mpr (hmax (marker-wrap+hi) (Finset.mem_univ _)))
    have b := mul_nonneg hd (sub_nonneg.mpr (hmin (marker-wrap+lo) (Finset.mem_univ _)))
    have e := mul_pos (sub_pos.mpr hN) pos
    nlinarith only [row hi, row lo, a, b, e]
  have fixed (i : G) : c i = c lo :=
    le_antisymm ((hmax i (Finset.mem_univ _)).trans_eq flat) (hmin i (Finset.mem_univ _))
  have total : c lo * (∑ i : G, x i) = 0 := by
    calc
      _ = ∑ i : G, c i * x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [fixed i]
      _ = 0 := by simpa using rel 0
  exact fun i => (fixed i).trans ((mul_eq_zero.mp total).resolve_right mass)

theorem cyclicPN_shifts_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    LinearIndependent ℚ (fun i n : ZMod (outerLength p q) => cyclicPN p q (n+i)) := by
  letI : NeZero (outerLength p q) := ⟨(outerLength_pos hp hq hqp).ne'⟩
  have gap_lt : p-q < p*q := lt_of_lt_of_le (Nat.sub_lt (by omega) hq.pos)
    (Nat.le_mul_of_pos_right p hq.pos)
  exact independent_of_two_jumps (cyclicPN p q) 1 q 0 (p-q : ℕ) (p*q : ℕ)
    (by positivity) (by exact_mod_cast gap_lt) (cyclicPN_sum_pos hp hq hqp).ne'
    (cyclicPN_forward_difference hp hq hqp)

/-- A recurrence of order r<L would kill a linear combination of r+1
distinct shifts whose last coefficient is one. -/
private theorem recurrence_order_ge_of_independent {L r : ℕ} [NeZero L] (x : ZMod L → ℚ)
    (indep : LinearIndependent ℚ (fun i n : ZMod L => x (n+i)))
    (c : Fin r → ℚ) (recurrence : ∀ n : ZMod L,
      x (n + (r : ZMod L)) = ∑ i : Fin r, c i * x (n + (i.val : ZMod L))) : L ≤ r := by
  classical
  by_contra hn
  have hr : r < L := by omega
  let embed (i : Fin (r+1)) : ZMod L := i.val
  have inj : Function.Injective embed := by
    intro i j eq
    apply Fin.ext
    have h := congrArg (fun t : ZMod L => t.val) eq
    change (i.val : ZMod L).val = (j.val : ZMod L).val at h
    have hi : i.val < L := by have := i.isLt; omega
    have hj : j.val < L := by have := j.isLt; omega
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using h
  let v (i : Fin (r+1)) (n : ZMod L) : ℚ := x (n + embed i)
  have lin : LinearIndependent ℚ v := indep.comp embed inj
  let w : Fin (r+1) → ℚ := Fin.lastCases 1 (fun j => -c j)
  have kills : (∑ i : Fin (r+1), w i • v i) = 0 := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [w, v, embed, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc,
      Fin.val_last, neg_mul, Finset.sum_neg_distrib, one_mul]
    rw [recurrence n, neg_add_cancel]
  have bad := (Fintype.linearIndependent_iff.mp lin) w kills (Fin.last r)
  have one_zero : (1 : ℚ) = 0 := by simpa only [w, Fin.lastCases_last] using bad
  exact one_ne_zero one_zero

/-- Minimum order of a homogeneous rational recurrence for the full PN zero orbit. -/
theorem full_orbit_order : FullOrbitOrderClaim := by
  intro p q hp hq hqp
  letI : NeZero (outerLength p q) := ⟨(outerLength_pos hp hq hqp).ne'⟩
  refine ⟨full_orbit_order_attained hp hq hqp, ?_⟩
  rintro r ⟨c, hrec⟩
  apply recurrence_order_ge_of_independent (cyclicPN p q) (cyclicPN_shifts_independent hp hq hqp) c
  intro s
  have lifted (n : ℕ) :
      cyclicPN p q ((n+r : ℕ) : ZMod (outerLength p q)) =
        ∑ i : Fin r, c i * cyclicPN p q ((n+i.val : ℕ) : ZMod (outerLength p q)) := by
    simpa only [cyclicPN_natCast hp hq hqp] using hrec n
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using lifted s.val

end PnScaling

#print axioms PnScaling.cyclicPN_forward_difference
#print axioms PnScaling.cyclicPN_shifts_independent
#print axioms PnScaling.full_orbit_order
