import Research.PnFullPeriod
import Research.PnPeriodConstruction
import Mathlib.Data.Nat.ModEq

/-! # Recoverable period labels from sparse homogeneous relations
By Dom the Developer. The exponents are explicitly listed and equal exponents
have been combined. The span bound concerns the difference of exponents.
-/
namespace PnScaling

/-- The coefficient total in each residue class vanishes. -/
theorem sparse_residue_sum_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q < p)
    (s : Finset ℕ) (a : ℕ → ℚ)
    (rel : ∀ n : ℕ, ∑ j ∈ s, a j * (orbit (p*q) (n+j) : ℚ) = 0)
    (r : ZMod (outerLength p q)) :
    (∑ j ∈ s, if (j : ZMod (outerLength p q)) = r then a j else 0) = 0 := by
  classical
  letI : NeZero (outerLength p q) := ⟨(outerLength_pos hp hq ho).ne'⟩
  let w (v : ZMod (outerLength p q)) : ℚ :=
    ∑ j ∈ s, if (j : ZMod (outerLength p q)) = v then a j else 0
  have lifted (n : ℕ) :
      ∑ j ∈ s, a j * cyclicPN p q ((n+j : ℕ) : ZMod (outerLength p q)) = 0 := by
    simpa only [cyclicPN_natCast hp hq ho] using rel n
  have cyc (t : ZMod (outerLength p q)) :
      ∑ j ∈ s, a j * cyclicPN p q (t + (j : ZMod (outerLength p q))) = 0 := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using lifted t.val
  refine (Fintype.linearIndependent_iff.mp (cyclicPN_shifts_independent hp hq ho)) w ?_ r
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  calc
    _ = ∑ j ∈ s, ∑ v : ZMod (outerLength p q),
          (if (j : ZMod (outerLength p q)) = v then a j else 0) * cyclicPN p q (t+v) := by
      simp only [w, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ j ∈ s, a j * cyclicPN p q (t + (j : ZMod (outerLength p q))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_mul]
    _ = 0 := cyc t

private theorem small_multiplier {N L m K : ℕ}
    (hm : 0 < m) (hL : 0 < L) (half : N < 2*L) (span : m*L ≤ K*N) : m < 2*K := by
  have hK : 0 < K := by
    by_contra h
    have hk0 : K = 0 := by omega
    rw [hk0, Nat.zero_mul] at span
    have pos := Nat.mul_pos hm hL
    omega
  by_contra large
  have low : (2*K)*L ≤ m*L := Nat.mul_le_mul_right L (by omega)
  have high : K*N < K*(2*L) := Nat.mul_lt_mul_of_pos_left half hK
  have rearrange : K*(2*L) = (2*K)*L := by ac_rfl
  omega

/-- A nonzero smallest term has a partner at a positive multiple of L.
For span at most K*N, fewer than 2*K possible multipliers need be tested. -/
theorem sparse_period_partner {p q i K : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q < p)
    (s : Finset ℕ) (a : ℕ → ℚ) (hi : i ∈ s) (hai : a i ≠ 0)
    (span : ∀ j ∈ s, a j ≠ 0 → i ≤ j ∧ j-i ≤ K*(p*q))
    (rel : ∀ n : ℕ, ∑ j ∈ s, a j * (orbit (p*q) (n+j) : ℚ) = 0) :
    ∃ j ∈ s, a j ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m < 2*K ∧ j-i = m * outerLength p q := by
  classical
  let R (j : ℕ) : ZMod (outerLength p q) := j
  have hz : (∑ j ∈ s, if R j = R i then a j else 0) = 0 :=
    sparse_residue_sum_zero hp hq ho s a rel (R i)
  have other : ∃ j ∈ s, j ≠ i ∧ a j ≠ 0 ∧ R j = R i := by
    by_contra none
    have single : (∑ j ∈ s, if R j = R i then a j else 0) =
        (if R i = R i then a i else 0) := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j hj ne
        by_cases eq : R j = R i
        · have za : a j = 0 := by
            by_contra nz
            exact none ⟨j, hj, ne, nz, eq⟩
          simp [eq, za]
        · simp [eq]
      · intro absent
        exact (absent hi).elim
    exact hai (by simpa using single.symm.trans hz)
  obtain ⟨j, hj, ne, nz, same⟩ := other
  obtain ⟨first, bound⟩ := span j hj nz
  have hr : i ≡ j [MOD outerLength p q] := by
    have h := congrArg ZMod.val same.symm
    simpa only [R, ZMod.val_natCast] using h
  obtain ⟨m, prod⟩ := (Nat.modEq_iff_dvd' first).mp hr
  have hm : 0 < m := by
    by_contra zero
    have eq : m = 0 := by omega
    simp [eq] at prod
    omega
  have product : j-i = m * outerLength p q := prod.trans (Nat.mul_comm _ _)
  exact ⟨j, hj, nz, m, hm, small_multiplier hm (outerLength_pos hp hq ho)
    (input_lt_twice_outerLength hq ho) (by rw [← product]; exact bound), product⟩

end PnScaling

#print axioms PnScaling.sparse_residue_sum_zero
#print axioms PnScaling.sparse_period_partner
