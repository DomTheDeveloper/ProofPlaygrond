import Research.SquareCollisionCount

/-! # Correctness of block-product gcds for a product of two primes -/

namespace Research.SquareCollisionCount

private theorem prime_dvd_block_iff {p : ℕ} (hp : p.Prime) (block : List ℕ) :
    p ∣ block.prod ↔ ∃ a ∈ block, p ∣ a := by
  induction block with
  | nil => simp [hp.not_dvd_one]
  | cons a rest ih => simp [hp.dvd_mul, ih]

/-- A list of positive candidates strictly below the larger prime can expose only the
smaller prime. Repetitions and the empty list are allowed. -/
theorem gcd_block_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (block : List ℕ)
    (bounds : ∀ a ∈ block, 0 < a ∧ a < q) :
    block.prod.gcd (p*q) = if block.any (fun a => decide (p ∣ a)) then p else 1 := by
  have hqnd : ¬q ∣ block.prod := by
    intro h
    obtain ⟨a, ha, hd⟩ := (prime_dvd_block_iff hq block).mp h
    exact (Nat.not_le_of_lt (bounds a ha).2) (Nat.le_of_dvd (bounds a ha).1 hd)
  rw [(hq.coprime_iff_not_dvd.mpr hqnd).gcd_mul_right_cancel_right]
  by_cases hit : p ∣ block.prod
  · have hm := (prime_dvd_block_iff hp block).mp hit
    simp [List.any_eq_true, hm, Nat.gcd_eq_right hit]
  · have hm := (prime_dvd_block_iff hp block).not.mp hit
    simp [List.any_eq_true, hm, (hp.coprime_iff_not_dvd.mpr hit).symm.gcd_eq_one]

/-- A block containing the smaller prime yields the exact ordered collision count by
substituting its gcd and the complementary quotient into the semiprime formula. -/
theorem count_eq_block_product {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hlt : p < q) (block : List ℕ)
    (bounds : ∀ a ∈ block, 0 < a ∧ a < q) (cover : p ∈ block) :
    let g := block.prod.gcd (p*q)
    count (p*q) = (2*g-1) * (2*((p*q)/g)-1) := by
  have hm : ∃ a ∈ block, p ∣ a := ⟨p, cover, dvd_refl p⟩
  have hg : block.prod.gcd (p*q) = p := by
    simp [gcd_block_product hp hq block bounds, List.any_eq_true, hm]
  simpa [hg, Nat.mul_div_cancel_left _ hp.pos] using
    count_distinct_odd_primes hp hq hop hoq hlt.ne

end Research.SquareCollisionCount
