import PnCycles
import Mathlib.Tactic

/-! # Minimum affine recurrence order through the first PN jump
By Dom the Developer. The same rational coefficients must fit every complete
window through the jump, including the window ending at the jump. -/
namespace PnScaling

def FitsAffineThrough (u : ℕ → ℚ) (stop order : ℕ) : Prop :=
  ∃ (b : ℚ) (c : Fin order → ℚ), ∀ n, n + order ≤ stop →
    u (n + order) = b + ∑ i, c i * u (n + i.val)

theorem no_short_affine_recurrence {q k : ℕ} {d : ℚ}
    (hd : d ≠ 0) (hk : k + 1 < q) (u : ℕ → ℚ)
    (hprefix : ∀ n, n < q → u n = (n : ℚ))
    (hjump : u q = (q : ℚ) + d) : ¬ FitsAffineThrough u q k := by
  rintro ⟨b, c, hrec⟩
  have model (n : ℕ) (hn : n + k ≤ q) :
      u (n + k) = b + (∑ i, c i) * (n : ℚ) + ∑ i, c i * (i.val : ℚ) := by
    have term (i : Fin k) : u (n + i.val) = (n : ℚ) + (i.val : ℚ) := by
      rw [hprefix _ (by have := i.isLt; omega), Nat.cast_add]
    calc
      u (n + k) = b + ∑ i, c i * u (n + i.val) := hrec n hn
      _ = b + ∑ i, c i * ((n : ℚ) + (i.val : ℚ)) := by simp_rw [term]
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
  have h0 := model 0 (by omega)
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero, add_zero] at h0
  rw [hprefix k (by omega)] at h0
  have h1 := model 1 (by omega)
  rw [hprefix (1 + k) (by omega)] at h1
  simp only [Nat.cast_add, Nat.cast_one, mul_one] at h1
  have hmass : (∑ i, c i) = 1 := by linarith
  have hn : q - k + k = q := Nat.sub_add_cancel (by omega)
  have hn' : ((q - k : ℕ) : ℚ) + (k : ℚ) = (q : ℚ) := by exact_mod_cast hn
  have hlast := model (q - k) (by omega)
  rw [hn, hjump, hmass, one_mul] at hlast
  exact hd (by linarith)

/-- An intercept and the oldest entry suffice at the boundary. -/
theorem affine_recurrence_at_boundary (k : ℕ) (d : ℚ) (u : ℕ → ℚ)
    (hprefix : ∀ n, n < k + 2 → u n = (n : ℚ))
    (hjump : u (k + 2) = ((k + 2 : ℕ) : ℚ) + d) :
    FitsAffineThrough u (k + 2) (k + 1) := by
  classical
  refine ⟨((k + 1 : ℕ) : ℚ), (fun i => if i = 0 then 1 + d else 0), ?_⟩
  intro n hn
  have hs : (∑ i : Fin (k + 1), (if i = 0 then 1 + d else 0) * u (n + i.val)) =
      (1 + d) * u n := by simp [ite_mul]
  rw [hs]
  have hor : n = 0 ∨ n = 1 := by omega
  rcases hor with rfl | rfl
  · rw [Nat.zero_add, hprefix (k + 1) (by omega), hprefix 0 (by omega)] <;> simp
  · have he : 1 + (k + 1) = k + 2 := by omega
    rw [he, hjump, hprefix 1 (by omega)]
    push_cast <;> ring

theorem first_jump_least_order (k : ℕ) {d : ℚ} (hd : d ≠ 0) (u : ℕ → ℚ)
    (hprefix : ∀ n, n < k + 2 → u n = (n : ℚ))
    (hjump : u (k + 2) = ((k + 2 : ℕ) : ℚ) + d) :
    IsLeast {r : ℕ | FitsAffineThrough u (k + 2) r} (k + 1) := by
  refine ⟨affine_recurrence_at_boundary k d u hprefix hjump, ?_⟩
  intro r fits
  by_contra small
  exact no_short_affine_recurrence hd (by omega : r + 1 < k + 2) u hprefix hjump fits

theorem semiprime_first_jump_least_order {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    IsLeast {r : ℕ | FitsAffineThrough (fun n => (orbit (p*q) n : ℚ)) q r} (q-1) := by
  let k := q - 2
  have two := hq.two_le
  have size : k + 2 = q := by dsimp [k]; omega
  have gap : ((p - q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - q ≠ 0 by omega)
  have hL := outerLength_gt_q hp hq hqp
  have pref (n : ℕ) (hn : n < k + 2) : (orbit (p*q) n : ℚ) = (n : ℚ) := by
    have before : n < q := by omega
    rw [orbit_prefix hp hq hqp n (lt_trans before hL), if_pos before]
  have jump : (orbit (p*q) (k+2) : ℚ) = ((k+2 : ℕ) : ℚ) + ((p-q : ℕ) : ℚ) := by
    rw [size, orbit_prefix hp hq hqp q hL, if_neg (Nat.lt_irrefl q), Nat.cast_add]
  have h := first_jump_least_order k gap (fun n => (orbit (p*q) n : ℚ)) pref jump
  have pred : k + 1 = q - 1 := by omega
  simpa only [size, pred] using h

theorem orbit_correction_single_impulse {p q t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (ht : t + 1 < p*q - (p-q)) :
    orbit (p*q) (t+1) - (orbit (p*q) t + 1) = (if t+1 = q then p-q else 0) := by
  have prev : t < p*q - (p-q) := by omega
  rw [orbit_prefix hp hq hqp (t+1) ht, orbit_prefix hp hq hqp t prev]
  split_ifs <;> omega

/-- Scalars transported around a finite period vanish if the two scaling
factors have different powers over that period. -/
theorem periodic_scaled_zero {K : Type*} [Field K] (N d : K) (L : ℕ)
    (b : ℕ → K) (step : ∀ i, N * b i = d * b (i + 1))
    (period : ∀ i, b (i + L) = b i) (different : N ^ L ≠ d ^ L) :
    ∀ i, b i = 0 := by
  have transport : ∀ k i : ℕ, N ^ k * b i = d ^ k * b (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      calc
        N ^ (k + 1) * b i = N * (N ^ k * b i) := by ring
        _ = N * (d ^ k * b (i + k)) := by rw [ih i]
        _ = d ^ k * (N * b (i + k)) := by ring
        _ = d ^ k * (d * b (i + k + 1)) := by rw [step (i + k)]
        _ = d ^ (k + 1) * b (i + (k + 1)) := by
          simp only [pow_succ, mul_assoc, Nat.add_assoc]
  intro i
  have eq := transport L i
  rw [period i] at eq
  have zero : (N ^ L - d ^ L) * b i = 0 := by rw [sub_mul, eq, sub_self]
  exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr different)

/-- Periodicity supplies a homogeneous recurrence at this order. -/
theorem full_orbit_order_attained {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ∃ c : Fin (outerLength p q) → ℚ, ∀ n : ℕ,
      (orbit (p*q) (n + outerLength p q) : ℚ) = ∑ i, c i * (orbit (p*q) (n+i.val) : ℚ) := by
  classical
  let z : Fin (outerLength p q) := ⟨0, outerLength_pos hp hq hqp⟩
  refine ⟨fun i => if i = z then 1 else 0, ?_⟩
  intro n
  rw [orbit_periodic hp hq hqp n]
  simp [ite_mul, z]

/-- Full-period homogeneous order. The theorem is in Research.PnFullPeriod. -/
def FullOrbitOrderClaim : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    IsLeast {r : ℕ | ∃ c : Fin r → ℚ, ∀ n : ℕ,
      (orbit (p*q) (n+r) : ℚ) = ∑ i, c i * (orbit (p*q) (n+i.val) : ℚ)}
      (outerLength p q)

end PnScaling

#print axioms PnScaling.semiprime_first_jump_least_order
#print axioms PnScaling.orbit_correction_single_impulse
