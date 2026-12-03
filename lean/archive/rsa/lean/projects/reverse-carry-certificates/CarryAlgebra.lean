import Std

/-!
# Exact carry and discriminant certificates

By Dom the Developer.

These are identities and equivalences over the integers. A radix split and
candidate high words are explicit inputs. No theorem selects those words from
the product, asserts primality, or bounds a search running time.
-/

namespace ReverseCarryCertificates

/-- The two equations that certify a high-word product at a specified carry. -/
def CarryCertificate (a b h D E A B t : Int) : Prop :=
  A * B = D - t ∧ b * A + a * B = E + h * t

/-- The quadratic discriminant for a weighted sum and a product. -/
def discriminant (u v P s : Int) : Int := s * s - 4 * u * v * P

/-- Multiplication separates into its low product, cross term, and high product. -/
theorem product_expansion (a b h A B : Int) :
    (a + h * A) * (b + h * B) =
      a * b + h * (b * A + a * B + h * (A * B)) := by
  grind

/-- Cancelling a nonzero radix leaves exactly the high-word equation. -/
theorem exact_product_iff_high_equation (N a b h D E A B : Int)
    (hh : h ≠ 0) (hsplit : N - a * b = h * (h * D + E)) :
    (a + h * A) * (b + h * B) = N ↔
      b * A + a * B + h * (A * B) = h * D + E := by
  rw [product_expansion]
  constructor
  · intro hp
    apply Int.eq_of_mul_eq_mul_left hh
    omega
  · intro hhigh
    rw [hhigh]
    omega

/-- Exact integer multiplication is equivalent to an integer carry certificate. -/
theorem exact_product_iff_carry (N a b h D E A B : Int)
    (hh : h ≠ 0) (hsplit : N - a * b = h * (h * D + E)) :
    (a + h * A) * (b + h * B) = N ↔
      ∃ t : Int, CarryCertificate a b h D E A B t := by
  rw [exact_product_iff_high_equation N a b h D E A B hh hsplit]
  constructor
  · intro heq
    refine ⟨D - A * B, ?_⟩
    unfold CarryCertificate
    constructor <;> grind
  · rintro ⟨t, hprod, hsum⟩
    grind

/-- The high-word product fixes the carry uniquely. -/
theorem carry_unique (a b h D E A B t₁ t₂ : Int)
    (h₁ : CarryCertificate a b h D E A B t₁)
    (h₂ : CarryCertificate a b h D E A B t₂) : t₁ = t₂ := by
  obtain ⟨h₁, _⟩ := h₁
  obtain ⟨h₂, _⟩ := h₂
  omega

/-- A nonnegative cross term and a canonical remainder force a nonnegative carry. -/
theorem carry_nonnegative (a b h D E A B t : Int)
    (hh : 0 < h) (hE : E < h) (hcross : 0 ≤ b * A + a * B)
    (hc : CarryCertificate a b h D E A B t) : 0 ≤ t := by
  by_cases ht : 0 ≤ t
  · exact ht
  · have ht' : t ≤ -1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left ht' (Int.le_of_lt hh)
    have hsum := hc.2
    omega

/-- Nonnegative residue and high words justify the standard carry interval. -/
theorem carry_basic_bounds (a b h D E A B t : Int)
    (hh : 0 < h) (hE : E < h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : CarryCertificate a b h D E A B t) : 0 ≤ t ∧ t ≤ D := by
  have hcross : 0 ≤ b * A + a * B :=
    Int.add_nonneg (Int.mul_nonneg hb hA) (Int.mul_nonneg ha hB)
  have hprod := Int.mul_nonneg hA hB
  have hprod_eq := hc.1
  exact ⟨carry_nonnegative a b h D E A B t hh hE hcross hc, by omega⟩

/-- The certificate's cross term is divisible by every common residue divisor. -/
theorem common_divisor_carry_constraint (a b h D E A B t g : Int)
    (ha : g ∣ a) (hb : g ∣ b)
    (hc : CarryCertificate a b h D E A B t) :
    g ∣ E + h * t := by
  rw [← hc.2]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left hb) (Int.dvd_mul_of_dvd_left ha)

/-- Every weighted sum/product pair has a square discriminant. -/
theorem discriminant_identity (u v A B : Int) :
    discriminant u v (A * B) (v * A + u * B) =
      (v * A - u * B) * (v * A - u * B) := by
  unfold discriminant
  grind

/-- Signed square roots give both weighted coordinates without integer division. -/
theorem weighted_coordinates (u v A B : Int) :
    2 * v * A = (v * A + u * B) + (v * A - u * B) ∧
    2 * u * B = (v * A + u * B) - (v * A - u * B) := by
  constructor <;> grind

/-- Exact coordinate equations force the required weighted sum. -/
theorem coordinates_force_sum (u v A B s z : Int)
    (hA : 2 * v * A = s + z) (hB : 2 * u * B = s - z) :
    v * A + u * B = s := by
  have hA' : 2 * (v * A) = s + z := by simpa [Int.mul_assoc] using hA
  have hB' : 2 * (u * B) = s - z := by simpa [Int.mul_assoc] using hB
  omega

/-- A square discriminant and integral coordinates certify the high-word product. -/
theorem square_coordinates_force_product (u v P A B s z : Int)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hz : z * z = discriminant u v P s)
    (hA : 2 * v * A = s + z) (hB : 2 * u * B = s - z) :
    A * B = P := by
  unfold discriminant at hz
  have hm : (2 * v * A) * (2 * u * B) = (s + z) * (s - z) := by
    rw [hA, hB]
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero
    (Int.mul_ne_zero (by decide : (4 : Int) ≠ 0) hu) hv)
  show (4 * u * v) * (A * B) = (4 * u * v) * P
  grind

/-- Exact weighted product certificates are precisely integral square certificates. -/
theorem weighted_product_iff_square_certificate (u v P A B s : Int)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (A * B = P ∧ v * A + u * B = s) ↔
      ∃ z : Int, z * z = discriminant u v P s ∧
        2 * v * A = s + z ∧ 2 * u * B = s - z := by
  constructor
  · rintro ⟨hP, hs⟩
    refine ⟨v * A - u * B, ?_, ?_, ?_⟩
    · rw [← hP, ← hs, discriminant_identity]
    · grind
    · grind
  · rintro ⟨z, hz, hA, hB⟩
    exact ⟨square_coordinates_force_product u v P A B s z hu hv hz hA hB,
      coordinates_force_sum u v A B s z hA hB⟩

/-- Removing a common residue scale removes its square from the discriminant. -/
theorem discriminant_scale (g u v P s : Int) :
    discriminant (g * u) (g * v) P (g * s) =
      g * g * discriminant u v P s := by
  unfold discriminant
  grind

/-- A reduced weighted sum is exactly the original carry cross term. -/
theorem reduced_cross_term (g u v A B : Int) :
    (g * v) * A + (g * u) * B = g * (v * A + u * B) := by
  grind

/-- The reduced integer square certificate is equivalent to the original carry. -/
theorem reduced_carry_iff_square_certificate (g u v h D E A B t s : Int)
    (hg : g ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : g * s = E + h * t) :
    CarryCertificate (g * u) (g * v) h D E A B t ↔
      ∃ z : Int, z * z = discriminant u v (D - t) s ∧
        2 * v * A = s + z ∧ 2 * u * B = s - z := by
  rw [← weighted_product_iff_square_certificate u v (D - t) A B s hu hv]
  unfold CarryCertificate
  rw [reduced_cross_term]
  constructor
  · rintro ⟨hP, hsum⟩
    exact ⟨hP, Int.eq_of_mul_eq_mul_left hg (hsum.trans hs.symm)⟩
  · rintro ⟨hP, hsum⟩
    exact ⟨hP, by grind⟩

/-- The full reduced square certificate is necessary and sufficient for the exact product.

The first equation checks that the proposed reduced sum is an integer; the last
two equations check the proposed high-word divisions exactly. A square alone
is not asserted to suffice.
-/
theorem exact_product_iff_reduced_square_certificate
    (N g u v h D E A B : Int)
    (hg : g ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hh : h ≠ 0)
    (hsplit : N - (g * u) * (g * v) = h * (h * D + E)) :
    (g * u + h * A) * (g * v + h * B) = N ↔
      ∃ t s z : Int, g * s = E + h * t ∧
        z * z = discriminant u v (D - t) s ∧
        2 * v * A = s + z ∧ 2 * u * B = s - z := by
  rw [exact_product_iff_carry N (g * u) (g * v) h D E A B hh hsplit]
  constructor
  · rintro ⟨t, hc⟩
    let s := v * A + u * B
    have hs : g * s = E + h * t := by
      rw [← hc.2, reduced_cross_term]
    obtain ⟨z, hz, hA, hB⟩ :=
      (reduced_carry_iff_square_certificate g u v h D E A B t s hg hu hv hs).mp hc
    exact ⟨t, s, z, hs, hz, hA, hB⟩
  · rintro ⟨t, s, z, hs, hz, hA, hB⟩
    exact ⟨t,
      (reduced_carry_iff_square_certificate g u v h D E A B t s hg hu hv hs).mpr
        ⟨z, hz, hA, hB⟩⟩

/-- The unreduced carry discriminant has a difference-of-squares form in N. -/
theorem carry_discriminant_identity (N a b h D E t : Int)
    (hsplit : N - a * b = h * (h * D + E)) :
    h * h * discriminant a b (D - t) (E + h * t) =
      (2 * a * b + h * E + h * h * t) *
        (2 * a * b + h * E + h * h * t) - 4 * a * b * N := by
  unfold discriminant
  grind

end ReverseCarryCertificates
