import Research.SquareCollisionApprox
import Mathlib.Data.Nat.Sqrt

/-!
# Certified integer bounds on the square-collision count

The input s is a lower bound for both prime factors. A failed bounded trial
search supplies such a bound. The upper endpoint uses the integer midpoint
of a pair of odd factors.
-/

namespace Research.SquareCollisionInterval

/-- Count bounds for positive N and a certified lower bound s for both factors. -/
def bounds (N s : ℕ) : ℕ × ℕ :=
  (4*N+1-2*(s+N/s), 4*N+1-4*(Nat.sqrt (N-1)+1))

private theorem sum_le (p q s : ℕ) (hs : 0 < s) (hp : s ≤ p) (hq : s ≤ q) :
    p+q ≤ s+(p*q)/s := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have identity : (s+a+b)*s + a*b = (s+a)*(s+b) := by ring
  have div : s+a+b ≤ ((s+a)*(s+b))/s := (Nat.le_div_iff_mul_le hs).2 (by omega)
  omega

private theorem double_sqrt_le (p q : ℕ) (hop : Odd p) (hoq : Odd q)
    (hn : 0 < p*q) :
    2*(Nat.sqrt (p*q-1)+1) ≤ p+q := by
  obtain ⟨u, hu⟩ := hop
  obtain ⟨v, hv⟩ := hoq
  have amgm : p*q ≤ (u+v+1)*(u+v+1) := by
    rw [hu,hv]
    rcases le_total u v with huv | hvu
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      have id : (2*u+1)*(2*(u+d)+1) + d*d = (u+(u+d)+1)*(u+(u+d)+1) := by ring
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvu
      have id : (2*(v+d)+1)*(2*v+1) + d*d = (v+d+v+1)*(v+d+v+1) := by ring
      omega
  have root : Nat.sqrt (p*q-1) < u+v+1 := Nat.sqrt_lt.2 (by omega)
  omega

theorem bounds_correct {p q s : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hs : 0 < s) (hsp : s ≤ p) (hsq : s ≤ q) :
    let I := bounds (p*q) s
    I.1 ≤ SquareCollisionCount.count (p*q) ∧ SquareCollisionCount.count (p*q) ≤ I.2 := by
  have count_sum := SquareCollisionCount.count_plus_twice_sum hp hq hop hoq hne
  have above := sum_le p q s hs hsp hsq
  have below := double_sqrt_le p q hop hoq (Nat.mul_pos hp.pos hq.pos)
  dsimp [bounds]
  omega

/-- Checking all candidates 2 through t+1 supplies the lower bound t+2. -/
theorem bounds_after_probe {p q t : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hnone : (SquareCollisionApprox.probe (p*q) t).1 = none) :
    let I := bounds (p*q) (t+2)
    I.1 ≤ SquareCollisionCount.count (p*q) ∧ SquareCollisionCount.count (p*q) ≤ I.2 := by
  have miss := (SquareCollisionApprox.probe_spec (p*q) t).2.2 hnone
  have hpN : p < p*q := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hqN : q < p*q := by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  apply bounds_correct hp hq hop hoq hne (by omega)
  · by_contra! bad
    exact miss p hp.two_le (by omega) hpN (Nat.dvd_mul_right p q)
  · by_contra! bad
    exact miss q hq.two_le (by omega) hqN (Nat.dvd_mul_left q p)

example : bounds 35 4 = (117,117) := by
  have low : 5 ≤ Nat.sqrt 34 := Nat.le_sqrt.2 (by decide)
  have high : Nat.sqrt 34 < 6 := Nat.sqrt_lt.2 (by decide)
  have rt : Nat.sqrt 34 = 5 := by omega
  change (117, 141-4*(Nat.sqrt 34+1)) = (117,117)
  rw [rt]

end Research.SquareCollisionInterval
