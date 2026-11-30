module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The signed shift is represented by antiperiodic sequences on ℕ.
The recurrence is written at index i+1 to avoid a truncated predecessor. -/
@[expose] public section

namespace LatticeSupport

private theorem close_eq {x : ℚ} {m k : ℤ}
    (close : |x - (m : ℚ)| < 1) (hx : x = k) : x = m := by
  subst x
  have h := abs_lt.mp close
  have h₁ : k - m < 1 := by exact_mod_cast h.2
  have h₂ : -1 < k - m := by exact_mod_cast h.1
  have : k = m := by omega
  rw [this]

private theorem repeat_shift {α : Type*} (f : ℕ → α) {p : ℕ}
    (hp : ∀ j, f (j+p) = f j) (j k : ℕ) : f (j+k*p) = f j := by
  induction k with
  | zero => simp
  | succ k ih => simpa [Nat.succ_mul, ← Nat.add_assoc] using (hp (j+k*p)).trans ih

theorem dense_of_recurrence (z : ℕ → ℤ) (v : ℕ → ℚ)
    {d : ℕ} (hd : 0 < d) (even : Even d)
    (antiZ : ∀ i, z (i+d) = -z i) (antiV : ∀ i, v (i+d) = -v i)
    {a γ : ℚ} (ha : 2*γ < a) (hz : ∀ i, |(z i : ℚ)| ≤ γ)
    (hv : ∀ i, |v i| ≤ γ)
    (rec : ∀ i, a*(v (i+1)-(z (i+1) : ℚ)) = z i - v (i+2))
    (nonzero : ∃ i, z i ≠ 0) : ∀ i k, v i ≠ (k : ℤ) := by
  have apos : 0 < a := by have := (abs_nonneg _).trans (hv 0); linarith
  have close (i : ℕ) : |v (i+1) - (z (i+1) : ℚ)| < 1 := by
    have hh := congrArg abs (rec i)
    rw [abs_mul, abs_of_pos apos] at hh
    have bound := (abs_sub_le (z i : ℚ) 0 (v (i+2)))
    simp only [sub_zero, zero_sub, abs_neg] at bound
    have hlt : a * |v (i+1) - (z (i+1) : ℚ)| < a * 1 := by
      rw [hh, mul_one]; linarith [hz i, hv (i+2)]
    exact (mul_lt_mul_iff_right₀ apos).mp hlt
  intro i k bad
  have start : v (i+2*d) = k := by
    rw [show i+2*d = (i+d)+d by omega, antiV, antiV, neg_neg, bad]
  let j := i+2*d
  have jp : 0 < j := by dsimp [j]; omega
  have equal_tail (n : ℕ) : v (j+n) = z (j+n) := by
    induction n with
    | zero =>
      simpa only [Nat.add_zero] using
        close_eq (x := v j) (m := z j) (by simpa [Nat.sub_add_cancel jp] using close (j-1)) start
    | succ n ih =>
      let t := j+n-1
      have ht : t+1 = j+n := by dsimp [t]; omega
      have ht' : t+2 = j+n.succ := by omega
      have eqn := rec t
      rw [ht, ih, sub_self, mul_zero, ht'] at eqn
      exact close_eq (close (j+n)) (k := z t) (by linarith)
  have two (n : ℕ) : z (j+n+2) = z (j+n) := by
    have h := rec (j+n)
    change a * (v (j+(n+1)) - (z (j+(n+1)) : ℚ)) =
      (z (j+n) : ℚ) - v (j+(n+2)) at h
    rw [equal_tail, sub_self, mul_zero, equal_tail] at h
    exact_mod_cast (sub_eq_zero.mp h.symm).symm
  obtain ⟨m, hm⟩ := even
  have vanish (n : ℕ) : z (j+n) = 0 := by
    have per := repeat_shift (fun t => z (j+t)) (p:=2)
      (fun t => by simpa [Nat.add_assoc] using two t) n m
    change z (j+(n+m*2)) = z (j+n) at per
    rw [show j+(n+m*2) = (j+n)+d by omega, antiZ] at per
    omega
  obtain ⟨w, hw⟩ := nonzero
  have large : j ≤ w+j*(2*d) := by
    have := Nat.mul_le_mul_left j (show 1 ≤ 2*d by omega)
    omega
  have back := repeat_shift z (p:=2*d) (fun t => by
    rw [show t+2*d = (t+d)+d by omega, antiZ, antiZ, neg_neg]) w j
  rw [← back] at hw
  exact hw (by simpa [Nat.add_sub_of_le large] using vanish (w+j*(2*d)-j))

end LatticeSupport
