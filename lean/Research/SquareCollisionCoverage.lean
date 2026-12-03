import Research.SquareCollisionFermat
import Mathlib.NumberTheory.Bertrand

/-!
# Bounds on which semiprimes bounded trial division and Fermat centers can cover

By Dom the Developer.
-/

namespace Research.SquareCollisionCount

/-- When q ≥ 2p and p ≥ 12F, the proper midpoint occurs after the first F centers. -/
theorem first_centers_miss_of_double {p q F : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hop : Odd p) (hoq : Odd q) (hd : 2*p ≤ q) (hf : 12*F ≤ p) :
    firstCenter (p*q) + F ≤ (p+q)/2 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨i,hi⟩ := hop
  obtain ⟨j,hj⟩ := hoq
  let y := (p+q)/2 - F
  have hmid : y+F = (p+q)/2 := by dsimp [y]; omega
  have h₂ : 2*y = 34*F+3*u+r := by omega
  have e : (2*y)^2 = 4*(p*q) + p*u + r*(20*F+2*u) + r^2 + 4*F^2 := by
    rw [h₂,hr,hu]
    ring
  have expand : (2*y)^2 = 4*y^2 := by ring
  have hs : p*q ≤ y^2 := by rw [expand] at e; omega
  have H := @Nat.sqrt_lt' (p*q-1) y
  have positive := Nat.mul_pos hp hq
  unfold firstCenter
  omega

/-- Arbitrarily large distinct odd prime products with q at most four times p
evade any specified prefix B and initial F consecutive Fermat centers. -/
theorem exists_semiprime_beyond_both_budgets (B F minSize : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ minSize < p ∧
      2*p < q ∧ q ≤ 4*p ∧
      ∀ i < F, centerAccepts (p*q) (firstCenter (p*q)+i) = false := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (B + minSize + 12*F + 3)
  obtain ⟨q,hq,hpq,hupper⟩ := Nat.exists_prime_lt_and_le_two_mul (2*p) (by omega)
  have hop := hp.odd_of_ne_two (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have hwindow := first_centers_miss_of_double hp.pos hq.pos hop hoq hpq.le
    (show 12*F ≤ p by omega)
  refine ⟨p,q,hp,hq,by omega,by omega,hpq,by omega,?_⟩
  intro i hi
  cases he : centerAccepts (p*q) (firstCenter (p*q)+i) with
  | false => rfl
  | true =>
    have := (centerAccepts_iff hp hq hop hoq (by omega)).mp he
    omega


/-- Excluding positive factor candidates below s bounds every midpoint. -/
theorem midpoint_le_prefix_ceiling {p q s : ℕ} (hs : 0 < s) (hp : s ≤ p) (hq : s ≤ q) :
    (p+q)/2 ≤ (s^2+p*q)/(2*s) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
  have hprod : (p+q)*s+u*v=s^2+p*q := by rw [hu,hv]; ring
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*s)).mpr
  calc
    _ = (2*((p+q)/2))*s := by ring
    _ ≤ (p+q)*s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by omega

/-- The upper center allowed by the prefix lies inside the next K centers
(after F initial misses) exactly when the displayed integer precision test holds. -/
theorem prefix_ceiling_lt_window_end_iff {N s F K : ℕ} (hn : 0 < N)
    (hs : 0 < s) (hsA : s ≤ firstCenter N) :
    (s^2+N)/(2*s) < firstCenter N+F+K ↔
      (firstCenter N-s)^2 < firstCenter N^2-N + 2*s*(F+K) := by
  let a := firstCenter N
  change (s^2+N)/(2*s) < a+F+K ↔ (a-s)^2 < a^2-N + 2*s*(F+K)
  have hround : (N-1).sqrt < a := by simp [a, firstCenter]
  have hlo := (@Nat.sqrt_lt' (N-1) a).mp hround
  have hsum : N+(a^2-N) = a^2 := by omega
  have cert : s^2+N+(a^2-N) = 2*s*a+(a-s)^2 := by
    rw [Nat.add_assoc, hsum]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show s ≤ a from hsA)
    rw [hu, Nat.add_sub_cancel_left]
    ring
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*s)]
  have expand : (a+F+K)*(2*s) = 2*s*a+2*s*(F+K) := by ring
  rw [expand]
  omega

end Research.SquareCollisionCount
