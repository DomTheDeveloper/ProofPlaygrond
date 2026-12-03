import RSA.SharedCoordinateInjectivity

/-!
# Exact joint spectrum of shared coordinates and row multipliers

By Dom the Developer.
-/

namespace RSA.SharedCoordinateInjectivity

/-- Two distinct rows with multiplier `M` and coordinate `S`. -/
def CollisionAt (p q M S : Nat) : Prop :=
  ∃ a b c d : Nat, a * b = M ∧ c * d = M ∧ a ≠ c ∧
    rowCoordinate p q a b = S ∧ rowCoordinate p q c d = S

/-- The products and sums of distinct factor partners describe every collision. -/
theorem collisionAt_iff_scales (p q M S : Nat) (hp : 0 < p) (hq : 0 < q)
    (cop : Nat.Coprime p q) (hm : 0 < M) :
    CollisionAt p q M S ↔ ∃ k l : Nat, 0 < k ∧ 0 < l ∧ k ≠ l ∧
      M = (p * q) * (k * l) ∧ S = (p * q) * (k + l) := by
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hne, hs, ht⟩
    obtain ⟨k, l, ha, hb, _, _, hkl⟩ := collision_scaled_form p q a b c d hp hq cop
      (hab.trans hcd.symm) hne (hs.trans ht.symm)
    have prod : M = (p * q) * (k * l) := by rw [← hab, ha, hb]; ac_rfl
    have pos : 0 < (p * q) * (k * l) := prod ▸ hm
    have poskl := Nat.pos_of_mul_pos_left pos
    refine ⟨k, l, Nat.pos_of_mul_pos_right poskl, Nat.pos_of_mul_pos_left poskl, hkl, prod, ?_⟩
    rw [← hs, ha, hb]
    unfold rowCoordinate
    rw [Nat.mul_add]
    ac_rfl
  · rintro ⟨k, l, _, _, hkl, hM, hS⟩
    refine ⟨p * k, q * l, p * l, q * k, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hM]; ac_rfl
    · rw [hM]; ac_rfl
    · exact fun h => hkl (Nat.mul_left_cancel hp h)
    · rw [hS]; unfold rowCoordinate; rw [Nat.mul_add]; ac_rfl
    · rw [hS]; unfold rowCoordinate; rw [Nat.mul_add]; ac_rfl

/-- Precisely the multiples with quotient at least two admit positive collisions. -/
theorem exists_collision_iff_multiplier (p q M : Nat) (hp : 0 < p) (hq : 0 < q)
    (cop : Nat.Coprime p q) (hm : 0 < M) :
    (∃ S, CollisionAt p q M S) ↔ ∃ t : Nat, 2 ≤ t ∧ M = (p * q) * t := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨k, l, hk, hl, hkl, hM, _⟩ := (collisionAt_iff_scales p q M S hp hq cop hm).mp h
    exact ⟨k * l, positive_distinct_product_ge_two k l hk hl hkl, hM⟩
  · rintro ⟨t, ht, hM⟩
    refine ⟨(p * q) * (1 + t), (collisionAt_iff_scales p q M _ hp hq cop hm).mpr ?_⟩
    exact ⟨1, t, by decide, by omega, by omega, by simpa using hM, rfl⟩

/-- Cross-product test for distinct rows with positive first coefficients. -/
theorem distinct_coordinate_eq_iff_cross_product (p q M a b c d : Nat)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c)
    (hab : a * b = M) (hcd : c * d = M) (hne : a ≠ c) :
    rowCoordinate p q a b = rowCoordinate p q c d ↔ (a * c) * q = M * p := by
  constructor
  · intro hs
    have cross := distinct_collision_crossed p q a b c d hp hq (hab.trans hcd.symm) hne hs
    calc
      (a * c) * q = c * (a * q) := by ac_rfl
      _ = c * (d * p) := by rw [cross.1]
      _ = (c * d) * p := by ac_rfl
      _ = M * p := by rw [hcd]
  · intro h
    have h₁ : a * q = d * p := Nat.mul_left_cancel hc (by
      calc
        c * (a * q) = (a * c) * q := by ac_rfl
        _ = M * p := h
        _ = c * (d * p) := by rw [← hcd]; ac_rfl)
    have h₂ : c * q = b * p := Nat.mul_left_cancel ha (by
      calc
        a * (c * q) = (a * c) * q := by ac_rfl
        _ = M * p := h
        _ = a * (b * p) := by rw [← hab]; ac_rfl)
    unfold rowCoordinate
    rw [h₁, h₂, Nat.add_comm]

/-- A common factor of the weights scales the coordinate by the same factor. -/
theorem rowCoordinate_scale (g p q a b : Nat) :
    rowCoordinate (g * p) (g * q) a b = g * rowCoordinate p q a b := by
  unfold rowCoordinate
  rw [Nat.mul_add]
  ac_rfl

theorem collisionAt_scale_iff (g p q M S : Nat) (hg : 0 < g) :
    CollisionAt (g * p) (g * q) M S ↔ ∃ T, CollisionAt p q M T ∧ S = g * T := by
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hne, hs, ht⟩
    rw [rowCoordinate_scale] at hs ht
    have he := Nat.mul_left_cancel hg (hs.trans ht.symm)
    exact ⟨rowCoordinate p q a b, ⟨a, b, c, d, hab, hcd, hne, rfl, he.symm⟩, hs.symm⟩
  · rintro ⟨T, ⟨a, b, c, d, hab, hcd, hne, hs, ht⟩, hS⟩
    refine ⟨a, b, c, d, hab, hcd, hne, ?_, ?_⟩
    · rw [rowCoordinate_scale, hs, hS]
    · rw [rowCoordinate_scale, ht, hS]

/-- Joint collision spectrum with arbitrary positive weights. -/
theorem collisionAt_iff_gcd_scales (p q M S : Nat) (hp : 0 < p) (hq : 0 < q)
    (hm : 0 < M) :
    let g := Nat.gcd p q
    let B := (p / g) * (q / g)
    CollisionAt p q M S ↔ ∃ k l : Nat, 0 < k ∧ 0 < l ∧ k ≠ l ∧
      M = B * (k * l) ∧ S = g * (B * (k + l)) := by
  let g := Nat.gcd p q
  let u := p / g
  let v := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hu : 0 < u := Nat.div_gcd_pos_of_pos_left q hp
  have hv : 0 < v := Nat.div_gcd_pos_of_pos_right p hq
  have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hpu : g * u = p := by
    simpa [u, g, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have hqv : g * v = q := by
    simpa [v, g, Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have scaled := collisionAt_scale_iff g u v M S hg
  rw [hpu, hqv] at scaled
  constructor
  · intro h
    obtain ⟨T, hc, ht⟩ := scaled.mp h
    obtain ⟨k, l, hk, hl, hkl, hM, hT⟩ := (collisionAt_iff_scales u v M T hu hv cop hm).mp hc
    exact ⟨k, l, hk, hl, hkl, hM, ht.trans (congrArg (fun x => g * x) hT)⟩
  · rintro ⟨k, l, hk, hl, hkl, hM, hS⟩
    apply scaled.mpr
    exact ⟨(u * v) * (k + l), (collisionAt_iff_scales u v M _ hu hv cop hm).mpr
      ⟨k, l, hk, hl, hkl, hM, rfl⟩, hS⟩

end RSA.SharedCoordinateInjectivity
