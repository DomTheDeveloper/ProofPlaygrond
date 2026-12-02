import HeightObstruction
import ChainBalance

/-! Primality of the entire chain forced by a Mersenne square with
nonnegative height contribution. Dom the Developer. -/

namespace UnitaryChain

open UnitaryHeightObstruction

private theorem entry_ge {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : p ≤ entry p j := by
  have ha : 1 ≤ 2^j := Nat.one_le_two_pow
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  simp only [entry, Nat.add_sub_cancel_left]
  nlinarith [Nat.mul_le_mul_right k ha]

private theorem entry_odd {p : ℕ} (ho : Odd p) (j : ℕ) : Odd (entry p j) := by
  obtain ⟨k, hk⟩ := ho
  have hd : p-1 = 2*k := by omega
  use 2^j*k
  rw [entry,hd]
  ring

private theorem entry_prime_of_height (h : Height) {p b j : ℕ} (hp : 3 ≤ p)
    (ho : Odd p) (hm : 2^b = p+1) (hj : j < b)
    (hw : h.weight (entry p j) ≤ b+j) : (entry p j).Prime := by
  have hge := entry_ge (by omega : 1 ≤ p) j
  have hpow : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ,hm] at hpow
  have hx : 2^j ≤ p-1 := by omega
  have hsub : p-1+1 = p := by omega
  apply h.prime_of_small_slack (d := 2*2^j) (by omega) (entry_odd ho j)
  · calc
      2 ^ h.weight (entry p j) ≤ 2^(b+j) := Nat.pow_le_pow_right (by decide) hw
      _ ≤ entry p j + 2*2^j := by
        rw [pow_add,hm,entry]
        nlinarith [congrArg (fun n => n*2^j) hsub]
  · dsimp [entry]
    nlinarith [Nat.mul_le_mul_left (2^j) hx]

theorem forced_primes (h : Height) {p b : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (hm : 2^b = p+1) (hs : h.weight (p^2+1) ≤ 2*b) :
    ∀ j < b, (entry p j).Prime := by
  have peel (k : ℕ) (hk : k < b) (hw : h.weight (entry p k) ≤ b+k) :
      ∀ j ≤ k, (entry p j).Prime := by
    induction k with
    | zero =>
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact entry_prime_of_height h hp ho hm hk hw
    | succ k ih =>
      have hpr := entry_prime_of_height h hp ho hm hk hw
      have hge := entry_ge (by omega : 1 ≤ p) (k+1)
      have prev := h.succPrime hpr (by omega)
      rw [entry_succ, h.mul (by decide) (by have := entry_ge (by omega : 1 ≤ p) k; omega), h.two] at prev
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · exact hpr
      · exact ih (by omega) (by omega) j (by omega)
  have hb : b ≠ 0 := by rintro rfl; simp at hm; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  have ht := terminal_square (by omega : 1 ≤ p) hm
  rw [← ht, entry_succ, h.mul (by decide) (by have := entry_ge (by omega : 1 ≤ p) k; omega),
      h.two] at hs
  intro j hj
  exact peel k (by omega) (by omega) j (by omega)

end UnitaryChain
