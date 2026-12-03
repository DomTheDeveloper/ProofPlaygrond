import RSA.EquationFamilies

/-!
# Injectivity and collision thresholds for shared-product coordinates

Rows with the same coefficient product have the same free-coordinate
discriminant, but need not have the same coordinate map. For positive coprime
`p,q`, a collision of distinct rows forces the common coefficient product to
be divisible by `p*q`. If that product is positive, the sharper necessary
bound is `2*(p*q)`: the first possible collision occurs at twice the product,
not at the product itself.

The algebra also proves a fibre bound of two rows without coprimality.
All statements concern explicitly supplied natural-number parameters. They
give neither a search procedure nor an efficient construction or recovery
claim. Natural coordinates are connected explicitly to the integer convention
in `EquationFamilies`.
-/

namespace RSA.SharedCoordinateInjectivity

/-- The `a*q + b*p` convention, with natural parameters. -/
def rowCoordinate (p q a b : Nat) : Nat := a * q + b * p

theorem rowCoordinate_cast (p q a b : Nat) :
    (rowCoordinate p q a b : Int) =
      RSA.EquationFamilies.weightedSum a b p q := by
  simp [rowCoordinate, RSA.EquationFamilies.weightedSum]

/-- Transfer the integer unordered-pair identity to natural coordinates. -/
theorem nat_pair_eq_or_swap (x y z t : Nat)
    (sum : x + y = z + t) (product : x * y = z * t) :
    (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
  have hs : (x : Int) + y = (z : Int) + t := by
    exact congrArg (fun n : Nat => (n : Int)) sum
  have hp : (x : Int) * y = (z : Int) * t := by
    exact congrArg (fun n : Nat => (n : Int)) product
  have alternatives := RSA.EquationFamilies.pair_eq_or_swap_of_sum_product
    x y z t hs hp
  rcases alternatives with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Equal coordinates at fixed product identify either the same row or the
crossed weighted pair. Coefficient positivity and coprimality are not needed. -/
theorem equal_coordinate_classification (p q a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (product : a * b = c * d)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) :
    (a = c ∧ b = d) ∨ (a * q = d * p ∧ b * p = c * q) := by
  have weightedProduct : (a * q) * (b * p) = (c * q) * (d * p) := by
    calc
      (a * q) * (b * p) = (a * b) * (p * q) := by grind
      _ = (c * d) * (p * q) := by rw [product]
      _ = (c * q) * (d * p) := by grind
  have alternatives := nat_pair_eq_or_swap (a * q) (b * p) (c * q) (d * p)
    same weightedProduct
  rcases alternatives with identical | crossed
  · exact Or.inl ⟨Nat.mul_right_cancel hq identical.1,
      Nat.mul_right_cancel hp identical.2⟩
  · exact Or.inr crossed

theorem distinct_collision_crossed (p q a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (product : a * b = c * d)
    (different : a ≠ c) (same : rowCoordinate p q a b = rowCoordinate p q c d) :
    a * q = d * p ∧ b * p = c * q := by
  rcases equal_coordinate_classification p q a b c d hp hq product same with h | h
  · exact False.elim (different h.1)
  · exact h

/-- In a distinct collision every first coefficient contains `p`, and every
second coefficient contains `q`. The coprimality premise is essential here. -/
theorem collision_row_divisibility (p q a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (product : a * b = c * d) (different : a ≠ c)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) :
    p ∣ a ∧ q ∣ b ∧ p ∣ c ∧ q ∣ d := by
  have crossed := distinct_collision_crossed p q a b c d hp hq product different same
  have hpa : p ∣ a := coprime.dvd_of_dvd_mul_right (by
    rw [crossed.1]
    exact Nat.dvd_mul_left p d)
  have hqb : q ∣ b := coprime.symm.dvd_of_dvd_mul_right (by
    rw [crossed.2]
    exact Nat.dvd_mul_left q c)
  have hpc : p ∣ c := coprime.dvd_of_dvd_mul_right (by
    rw [← crossed.2]
    exact Nat.dvd_mul_left p b)
  have hqd : q ∣ d := coprime.symm.dvd_of_dvd_mul_right (by
    rw [← crossed.1]
    exact Nat.dvd_mul_left q a)
  exact ⟨hpa, hqb, hpc, hqd⟩

theorem collision_forces_product_dvd (p q M a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (hab : a * b = M) (hcd : c * d = M) (different : a ≠ c)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : p * q ∣ M := by
  have divisibility := collision_row_divisibility p q a b c d hp hq coprime
    (hab.trans hcd.symm) different same
  rw [← hab]
  exact Nat.mul_dvd_mul divisibility.1 divisibility.2.1

/-- Every distinct collision has crossed scaled shape. Positivity of
the scales follows later from positivity of the common coefficient product. -/
theorem collision_scaled_form (p q a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (product : a * b = c * d) (different : a ≠ c)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) :
    ∃ k l : Nat, a = p * k ∧ b = q * l ∧ c = p * l ∧ d = q * k ∧ k ≠ l := by
  have crossed := distinct_collision_crossed p q a b c d hp hq product different same
  have divisibility := collision_row_divisibility p q a b c d hp hq coprime
    product different same
  rcases divisibility.1 with ⟨k, hk⟩
  rcases divisibility.2.1 with ⟨l, hl⟩
  have hc : c = p * l := Nat.mul_right_cancel hq (by
    rw [← crossed.2, hl]
    grind)
  have hd : d = q * k := Nat.mul_right_cancel hp (by
    rw [← crossed.1, hk]
    grind)
  refine ⟨k, l, hk, hl, hc, hd, ?_⟩
  intro equal
  exact different (by rw [hk, hc, equal])

theorem positive_distinct_product_ge_two (k l : Nat)
    (hk : 0 < k) (hl : 0 < l) (different : k ≠ l) : 2 ≤ k * l := by
  by_cases atLeastTwo : 2 ≤ k
  · have h := Nat.mul_le_mul atLeastTwo (show 1 ≤ l by omega)
    simpa using h
  · have one : k = 1 := by omega
    have two : 2 ≤ l := by omega
    simpa [one] using two

/-- The sharp positive collision threshold is twice `p*q`, not `p*q`. -/
theorem collision_multiplier_ge_twice_product (p q M a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q) (hM : 0 < M)
    (hab : a * b = M) (hcd : c * d = M) (different : a ≠ c)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : 2 * (p * q) ≤ M := by
  rcases collision_scaled_form p q a b c d hp hq coprime
    (hab.trans hcd.symm) different same with ⟨k, l, hk, hl, _, _, hkl⟩
  have productForm : M = (p * q) * (k * l) := by
    rw [← hab, hk, hl]
    grind
  have scalesPositive : 0 < k * l := by
    have h : 0 < (p * q) * (k * l) := by rw [← productForm]; exact hM
    exact Nat.pos_of_mul_pos_left h
  have two := positive_distinct_product_ge_two k l
    (Nat.pos_of_mul_pos_right scalesPositive) (Nat.pos_of_mul_pos_left scalesPositive) hkl
  rw [productForm]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left (p * q) two

theorem equal_rows_of_same_first_coordinate (p q a b c d : Nat)
    (hp : 0 < p) (first : a = c)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : a = c ∧ b = d := by
  refine ⟨first, Nat.mul_right_cancel hp ?_⟩
  unfold rowCoordinate at same
  rw [first] at same
  exact Nat.add_left_cancel same

/-- The map from fixed-product rows to coordinates is injective below the
sharp threshold. Positivity of `M` already forces all four coefficients positive. -/
theorem coordinate_injective_below_twice_product (p q M a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (hM : 0 < M) (small : M < 2 * (p * q))
    (hab : a * b = M) (hcd : c * d = M)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : a = c ∧ b = d := by
  by_cases first : a = c
  · exact equal_rows_of_same_first_coordinate p q a b c d hp first same
  · have large := collision_multiplier_ge_twice_product p q M a b c d
      hp hq coprime hM hab hcd first same
    omega

theorem coordinate_injective_below_product (p q M a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (hM : 0 < M) (small : M < p * q) (hab : a * b = M) (hcd : c * d = M)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : a = c ∧ b = d :=
  coordinate_injective_below_twice_product p q M a b c d hp hq coprime hM
    (by omega) hab hcd same

/-- Equality at `M = p*q` still cannot produce a distinct positive row. -/
theorem coordinate_injective_at_product (p q a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    (hab : a * b = p * q) (hcd : c * d = p * q)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : a = c ∧ b = d := by
  have positive := Nat.mul_pos hp hq
  exact coordinate_injective_below_twice_product p q (p * q) a b c d
    hp hq coprime positive (by omega) hab hcd same

/-- A multiplier coprime to `p*q` excludes every distinct collision. -/
theorem coordinate_injective_of_coprime_multiplier (p q M a b c d : Nat)
    (hp : 1 < p) (hq : 1 < q) (coprime : Nat.Coprime p q)
    (multiplierCoprime : Nat.Coprime M (p * q))
    (hab : a * b = M) (hcd : c * d = M)
    (same : rowCoordinate p q a b = rowCoordinate p q c d) : a = c ∧ b = d := by
  by_cases first : a = c
  · exact equal_rows_of_same_first_coordinate p q a b c d (by omega) first same
  · have divides := collision_forces_product_dvd p q M a b c d
      (by omega) (by omega) coprime hab hcd first same
    have one : p * q = 1 := multiplierCoprime.symm.eq_one_of_dvd divides
    have large : p ≤ p * q := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    omega

/-- Once two distinct rows in a fibre are fixed, every further row in that
fibre equals one of them. Coprimality and coefficient positivity are unnecessary. -/
theorem coordinate_fibre_at_most_two (p q M a b c d e f : Nat)
    (hp : 0 < p) (hq : 0 < q)
    (hab : a * b = M) (hcd : c * d = M) (hef : e * f = M)
    (different : a ≠ c)
    (sameAB : rowCoordinate p q a b = rowCoordinate p q c d)
    (sameAE : rowCoordinate p q a b = rowCoordinate p q e f) :
    (e = a ∧ f = b) ∨ (e = c ∧ f = d) := by
  have crossed := distinct_collision_crossed p q a b c d hp hq
    (hab.trans hcd.symm) different sameAB
  rcases equal_coordinate_classification p q a b e f hp hq
    (hab.trans hef.symm) sameAE with identical | otherCrossed
  · exact Or.inl ⟨identical.1.symm, identical.2.symm⟩
  · exact Or.inr ⟨Nat.mul_right_cancel hq (otherCrossed.2.symm.trans crossed.2),
      Nat.mul_right_cancel hp (otherCrossed.1.symm.trans crossed.1)⟩

/-- The lower bound is attained: `(p,2q)` and `(2p,q)` are distinct positive
rows with product `2pq` and a common weighted coordinate. -/
theorem exists_collision_at_twice_product (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * b = 2 * (p * q) ∧ c * d = 2 * (p * q) ∧ a ≠ c ∧
      rowCoordinate p q a b = rowCoordinate p q c d := by
  refine ⟨p, 2 * q, 2 * p, q, hp, by omega, by omega, hq, ?_, ?_, by omega, ?_⟩
  · grind
  · grind
  · unfold rowCoordinate
    grind

/-- Closed arithmetic witness at `p=2,q=3,M=12`, rather than at `M=6`. -/
theorem collision_example :
    Nat.Coprime 2 3 ∧ 2 * 6 = 12 ∧ 4 * 3 = 12 ∧ (2 : Nat) ≠ 4 ∧
      rowCoordinate 2 3 2 6 = 18 ∧ rowCoordinate 2 3 4 3 = 18 := by
  decide

end RSA.SharedCoordinateInjectivity
