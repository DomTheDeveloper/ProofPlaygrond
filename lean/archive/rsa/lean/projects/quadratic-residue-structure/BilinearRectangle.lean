module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

/-!
# Bilinear images and a common polynomial aggregate

A varying within-row step produces `a + u*r + h*j + w*r*j`. Scaling gives
a translated product of affine coordinates, so its collisions are product
collisions rather than one fixed affine collision direction.

One polynomial formed from the supplied columns evaluates every scaled row
product. A second polynomial formed from a rectangular block aggregates the
original, unscaled values by block evaluations and a final short tail. Its
row indices are independent of their ring values, retaining multiplicities
even when distinct indices become equal after reduction modulo a modulus.
The identities need no inverses and hold in commutative rings with zero
divisors. Prime support and unit tests tolerate repeated values; only the
scaled construction requires a hypothesis when its scale is removed.
Prime support concerns primes dividing represented values. It is not the
different assertion that a represented value divides a target integer.

The two degree bounds are the column count and the block area, respectively.
These identities supply no fast construction, evaluation algorithm, complete
cover, or bit-cost bound.
-/

@[expose] public section

namespace QuadraticResidueStructure

open scoped BigOperators

/-- The represented value when the within-row step is `h + w*r`. -/
def bilinearRectangleValue {R : Type*} [CommRing R]
    (a u h w r j : R) : R :=
  a + u * r + h * j + w * r * j

/-- Scaling identifies a bilinear value with a translated product.
This identity needs no invertibility or nonzero-scale assumption. -/
theorem bilinearRectangleValue_scaled {R : Type*} [CommRing R]
    (a u h w r j : R) :
    w * bilinearRectangleValue a u h w r j =
      (w * r + h) * (w * j + u) + (w * a - h * u) := by
  unfold bilinearRectangleValue
  ring

/-- Nonzero scaling in a domain makes value collisions precisely product
collisions; no condition on index differences is assumed. -/
theorem bilinearRectangleValue_collision_iff {R : Type*} [CommRing R] [IsDomain R]
    (a u h w r₁ r₂ j₁ j₂ : R) (nonzeroScale : w ≠ 0) :
    bilinearRectangleValue a u h w r₁ j₁ = bilinearRectangleValue a u h w r₂ j₂ ↔
      (w * r₁ + h) * (w * j₁ + u) = (w * r₂ + h) * (w * j₂ + u) := by
  constructor
  · intro equality
    have scaled := congrArg (fun value => w * value) equality
    rw [bilinearRectangleValue_scaled, bilinearRectangleValue_scaled] at scaled
    exact add_right_cancel scaled
  · intro equality
    apply mul_left_cancel₀ nonzeroScale
    rw [bilinearRectangleValue_scaled, bilinearRectangleValue_scaled, equality]

/-- Distinct represented values, with repetitions removed. -/
def bilinearRectangleImage {R : Type*} [CommRing R] [DecidableEq R]
    (a u h w : R) (rows columns : Finset R) : Finset R :=
  (rows.product columns).image (fun pair => bilinearRectangleValue a u h w pair.1 pair.2)

/-- The associated product image, also with product collisions removed. -/
def bilinearProductImage {R : Type*} [CommRing R] [DecidableEq R]
    (u h w : R) (rows columns : Finset R) : Finset R :=
  (rows.product columns).image (fun pair => (w * pair.1 + h) * (w * pair.2 + u))

/-- The whole distinct image transforms by the same affine scaling. -/
theorem bilinearRectangleImage_scaled_product {R : Type*} [CommRing R] [DecidableEq R]
    (a u h w : R) (rows columns : Finset R) :
    (bilinearRectangleImage a u h w rows columns).image
        (fun value => w * value - (w * a - h * u)) =
      bilinearProductImage u h w rows columns := by
  unfold bilinearRectangleImage bilinearProductImage
  rw [Finset.image_image]
  apply Finset.image_congr
  intro pair _
  dsimp only [Function.comp_apply]
  rw [bilinearRectangleValue_scaled]
  ring

/-- Distinct bilinear-image counting equals distinct product-image counting
when scaling is injective. This is not a closed cardinality formula. -/
theorem bilinearRectangleImage_card_eq_productImage {R : Type*}
    [CommRing R] [IsDomain R] [DecidableEq R]
    (a u h w : R) (rows columns : Finset R) (nonzeroScale : w ≠ 0) :
    (bilinearRectangleImage a u h w rows columns).card =
      (bilinearProductImage u h w rows columns).card := by
  have injectiveScaling : Function.Injective (fun value : R => w * value - (w * a - h * u)) := by
    intro first second equality
    exact mul_left_cancel₀ nonzeroScale (sub_left_injective equality)
  rw [← bilinearRectangleImage_scaled_product a u h w rows columns,
    Finset.card_image_of_injective _ injectiveScaling]

/-- One polynomial shared by every row. Its degree can grow with the
number of supplied columns. -/
noncomputable def bilinearColumnPolynomial {R : Type*} [CommRing R]
    (a u h w : R) (columns : Finset R) : Polynomial R :=
  ∏ j ∈ columns,
    (Polynomial.C (w * j + u) * Polynomial.X + Polynomial.C (w * a - h * u))

/-- The shared polynomial evaluates to a scaled row product, without any
division or unit hypothesis. -/
theorem bilinearColumnPolynomial_eval {R : Type*} [CommRing R]
    (a u h w r : R) (columns : Finset R) :
    (bilinearColumnPolynomial a u h w columns).eval (w * r + h) =
      w ^ columns.card * ∏ j ∈ columns, bilinearRectangleValue a u h w r j := by
  unfold bilinearColumnPolynomial
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have factorEquality :
      (∏ j ∈ columns, ((w * j + u) * (w * r + h) + (w * a - h * u))) =
        ∏ j ∈ columns, w * bilinearRectangleValue a u h w r j := by
    apply Finset.prod_congr rfl
    intro j _
    rw [bilinearRectangleValue_scaled]
    ring
  rw [factorEquality, Finset.prod_mul_distrib, Finset.prod_const]

/-- The dense representation has degree at most the column count. This
does not make that count logarithmic in its value. -/
theorem bilinearColumnPolynomial_natDegree_le {R : Type*} [CommRing R]
    (a u h w : R) (columns : Finset R) :
    (bilinearColumnPolynomial a u h w columns).natDegree ≤ columns.card := by
  unfold bilinearColumnPolynomial
  calc
    _ ≤ ∑ j ∈ columns,
        (Polynomial.C (w * j + u) * Polynomial.X +
          Polynomial.C (w * a - h * u)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ columns, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro j _
      exact Polynomial.natDegree_linear_le
    _ = columns.card := by simp

/-- All row products use the same polynomial. The scale exponent retains
every indexed occurrence, including repeated represented values. -/
theorem bilinearRectangle_product_evaluation {R : Type*} [CommRing R]
    (a u h w : R) (rows columns : Finset R) :
    (∏ r ∈ rows, (bilinearColumnPolynomial a u h w columns).eval (w * r + h)) =
      w ^ (rows.card * columns.card) *
        ∏ r ∈ rows, ∏ j ∈ columns, bilinearRectangleValue a u h w r j := by
  simp_rw [bilinearColumnPolynomial_eval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Nat.mul_comm columns.card rows.card]

/-- Prime support sees exactly the represented factors when the scale is
not divisible by that prime. This concerns a prime dividing a represented
value, not a represented value dividing a separate target. -/
theorem bilinearPolynomial_prime_support {R : Type*} [CommRing R]
    (a u h w p : R) (rows columns : Finset R) (primeP : Prime p)
    (scaleNotDivisible : ¬p ∣ w) :
    p ∣ (∏ r ∈ rows, (bilinearColumnPolynomial a u h w columns).eval (w * r + h)) ↔
      ∃ r ∈ rows, ∃ j ∈ columns, p ∣ bilinearRectangleValue a u h w r j := by
  rw [primeP.dvd_finsetProd_iff]
  simp_rw [bilinearColumnPolynomial_eval, primeP.dvd_mul]
  have scalePowerNotDivisible : ¬p ∣ w ^ columns.card :=
    fun divides => scaleNotDivisible (primeP.dvd_of_dvd_pow divides)
  simp only [scalePowerNotDivisible, false_or]
  simp_rw [primeP.dvd_finsetProd_iff]

/-- Deduplication preserves prime support of any finite indexed family.
The products and their prime-power multiplicities can still differ. -/
theorem indexed_product_prime_support_image {ι R : Type*} [CommMonoidWithZero R]
    [DecidableEq R] (indices : Finset ι) (value : ι → R) (p : R) (primeP : Prime p) :
    p ∣ (∏ i ∈ indices, value i) ↔ p ∣ (∏ d ∈ indices.image value, d) := by
  rw [primeP.dvd_finsetProd_iff, primeP.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, member, divides⟩
    exact ⟨value i, Finset.mem_image.mpr ⟨i, member, rfl⟩, divides⟩
  · rintro ⟨d, member, divides⟩
    rcases Finset.mem_image.mp member with ⟨i, indexMember, rfl⟩
    exact ⟨i, indexMember, divides⟩

/-- A unit scale makes the polynomial aggregate a unit exactly when all
represented values are units. Rings with zero divisors are permitted. -/
theorem bilinearPolynomial_isUnit_iff {R : Type*} [CommRing R]
    (a u h w : R) (rows columns : Finset R) (unitScale : IsUnit w) :
    IsUnit (∏ r ∈ rows, (bilinearColumnPolynomial a u h w columns).eval (w * r + h)) ↔
      ∀ r ∈ rows, ∀ j ∈ columns, IsUnit (bilinearRectangleValue a u h w r j) := by
  simp_rw [IsUnit.prod_iff, bilinearColumnPolynomial_eval]
  simp only [IsUnit.mul_iff, unitScale.pow, true_and, IsUnit.prod_iff]

/-- A polynomial encoding one rectangular block of the original values.
Row indices remain distinct even when their images in the coefficient ring
coincide. Neither the varying step nor the scale must be a unit. -/
noncomputable def bilinearBlockPolynomial {ι R : Type*} [CommRing R]
    (a u h w : R) (rows : Finset ι) (rowValue : ι → R) (width : Nat) : Polynomial R :=
  ∏ i ∈ rows, ∏ j ∈ Finset.range width,
    (Polynomial.C ((width : R) * (h + w * rowValue i)) * Polynomial.X +
      Polynomial.C (bilinearRectangleValue a u h w (rowValue i) (j : R)))

/-- Evaluating the block polynomial translates every column index by the
same block offset. This is an unscaled identity over any commutative ring. -/
theorem bilinearBlockPolynomial_eval {ι R : Type*} [CommRing R]
    (a u h w : R) (rows : Finset ι) (rowValue : ι → R) (width block : Nat) :
    (bilinearBlockPolynomial a u h w rows rowValue width).eval (block : R) =
      ∏ i ∈ rows, ∏ j ∈ Finset.range width,
        bilinearRectangleValue a u h w (rowValue i) ((width * block + j : Nat) : R) := by
  unfold bilinearBlockPolynomial
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  unfold bilinearRectangleValue
  push_cast
  ring

/-- Polynomial size is controlled by the number of indexed entries in a
block, including repetitions of the same ring value. -/
theorem bilinearBlockPolynomial_natDegree_le {ι R : Type*} [CommRing R]
    (a u h w : R) (rows : Finset ι) (rowValue : ι → R) (width : Nat) :
    (bilinearBlockPolynomial a u h w rows rowValue width).natDegree ≤
      rows.card * width := by
  unfold bilinearBlockPolynomial
  calc
    _ ≤ ∑ i ∈ rows, (∏ j ∈ Finset.range width,
        (Polynomial.C ((width : R) * (h + w * rowValue i)) * Polynomial.X +
          Polynomial.C (bilinearRectangleValue a u h w (rowValue i) (j : R)))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ rows, width := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j ∈ Finset.range width,
            (Polynomial.C ((width : R) * (h + w * rowValue i)) * Polynomial.X +
              Polynomial.C (bilinearRectangleValue a u h w (rowValue i) (j : R))).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.range width, (1 : Nat) := by
          apply Finset.sum_le_sum
          intro j _
          exact Polynomial.natDegree_linear_le
        _ = width := by simp
    _ = rows.card * width := by simp

private theorem product_range_blocks {M : Type*} [CommMonoid M]
    (f : Nat → M) (width blocks : Nat) :
    (∏ j ∈ Finset.range (width * blocks), f j) =
      ∏ k ∈ Finset.range blocks, ∏ j ∈ Finset.range width, f (width * k + j) := by
  induction blocks with
  | zero => simp
  | succ blocks inductionHypothesis =>
    rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ, inductionHypothesis]

/-- A rectangle product is the product of evaluations of one block
polynomial, followed by the exact tail. Zero widths, empty index sets,
repeated evaluation points, and zero divisors are all permitted. -/
theorem bilinearRectangle_block_product {ι R : Type*} [CommRing R]
    (a u h w : R) (rows : Finset ι) (rowValue : ι → R) (width blocks tail : Nat) :
    (∏ i ∈ rows, ∏ j ∈ Finset.range (width * blocks + tail),
      bilinearRectangleValue a u h w (rowValue i) (j : R)) =
      (∏ k ∈ Finset.range blocks,
        (bilinearBlockPolynomial a u h w rows rowValue width).eval (k : R)) *
      ∏ i ∈ rows, ∏ j ∈ Finset.range tail,
        bilinearRectangleValue a u h w (rowValue i) ((width * blocks + j : Nat) : R) := by
  simp_rw [Finset.prod_range_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [product_range_blocks, bilinearBlockPolynomial_eval]
  exact Finset.prod_comm

/-- The unscaled block aggregate preserves exactly the prime support of
all indexed entries, without assumptions on the varying row steps. -/
theorem bilinearRectangle_block_prime_support {ι R : Type*} [CommRing R]
    (a u h w p : R) (rows : Finset ι) (rowValue : ι → R)
    (width blocks tail : Nat) (primeP : Prime p) :
    p ∣ ((∏ k ∈ Finset.range blocks,
        (bilinearBlockPolynomial a u h w rows rowValue width).eval (k : R)) *
      ∏ i ∈ rows, ∏ j ∈ Finset.range tail,
        bilinearRectangleValue a u h w (rowValue i) ((width * blocks + j : Nat) : R)) ↔
      ∃ i ∈ rows, ∃ j ∈ Finset.range (width * blocks + tail),
        p ∣ bilinearRectangleValue a u h w (rowValue i) (j : R) := by
  rw [← bilinearRectangle_block_product]
  simp_rw [primeP.dvd_finsetProd_iff]

/-- The unscaled block aggregate is a unit exactly when every represented
entry is a unit. This assertion is separate from entry-divides-target tests. -/
theorem bilinearRectangle_block_isUnit_iff {ι R : Type*} [CommRing R]
    (a u h w : R) (rows : Finset ι) (rowValue : ι → R) (width blocks tail : Nat) :
    IsUnit ((∏ k ∈ Finset.range blocks,
        (bilinearBlockPolynomial a u h w rows rowValue width).eval (k : R)) *
      ∏ i ∈ rows, ∏ j ∈ Finset.range tail,
        bilinearRectangleValue a u h w (rowValue i) ((width * blocks + j : Nat) : R)) ↔
      ∀ i ∈ rows, ∀ j ∈ Finset.range (width * blocks + tail),
        IsUnit (bilinearRectangleValue a u h w (rowValue i) (j : R)) := by
  rw [← bilinearRectangle_block_product]
  simp_rw [IsUnit.prod_iff]

end QuadraticResidueStructure
