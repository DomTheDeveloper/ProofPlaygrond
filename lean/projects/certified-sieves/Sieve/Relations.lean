import Std

/-!
# Arithmetic relation certificates

These proofs combine supplied certificates. They do not discover relations,
select dependencies, compute algebraic square roots, or recover factors.
-/

namespace CertifiedSieve.Relations

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

def Congruent (modulus x y : Nat) : Prop := x % modulus = y % modulus

theorem congruent_mul {m a b c d : Nat}
    (h₁ : Congruent m a b) (h₂ : Congruent m c d) :
    Congruent m (a * c) (b * d) := by
  unfold Congruent at *
  calc
    (a * c) % m = ((a % m) * (c % m)) % m := Nat.mul_mod a c m
    _ = ((b % m) * (d % m)) % m := by rw [h₁, h₂]
    _ = (b * d) % m := (Nat.mul_mod b d m).symm

theorem products_congruent (m : Nat) (pairs : List (Nat × Nat))
    (certified : ∀ pair, pair ∈ pairs → Congruent m pair.1 pair.2) :
    Congruent m (product (pairs.map Prod.fst))
      (product (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [List.map_cons, product]
    apply congruent_mul
    · exact certified pair (by simp)
    · apply ih
      intro q hq
      exact certified q (by simp [hq])

theorem product_of_squares (xs : List Nat) :
    product (xs.map (fun x => x * x)) = product xs * product xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, product, ih]
    ac_rfl

def CertifiedSquareRelation (m : Nat) (pair : Nat × Nat) : Prop :=
  Congruent m (pair.1 * pair.1) pair.2

theorem combine_square_relations (m : Nat) (pairs : List (Nat × Nat))
    (certified : ∀ pair, pair ∈ pairs → CertifiedSquareRelation m pair)
    (root : Nat) (square_certificate : product (pairs.map Prod.snd) = root * root) :
    Congruent m
      (product (pairs.map Prod.fst) * product (pairs.map Prod.fst))
      (root * root) := by
  have h : Congruent m
      (product (pairs.map (fun pair => pair.1 * pair.1)))
      (product (pairs.map Prod.snd)) := by
    clear square_certificate
    induction pairs with
    | nil => rfl
    | cons pair pairs ih =>
      simp only [List.map_cons, product]
      apply congruent_mul
      · exact certified pair (by simp)
      · apply ih
        intro q hq
        exact certified q (by simp [hq])
  have squares : product (pairs.map (fun pair => pair.1 * pair.1)) =
      product (pairs.map Prod.fst) * product (pairs.map Prod.fst) := by
    simpa only [List.map_map, Function.comp_def] using product_of_squares (pairs.map Prod.fst)
  rw [squares, square_certificate] at h
  exact h

theorem even_exponent_square (base exponent : Nat) :
    base ^ (2 * exponent) = base ^ exponent * base ^ exponent := by
  have h : 2 * exponent = exponent + exponent := by omega
  rw [h, Nat.pow_add]

def evenPowerProduct (terms : List (Nat × Nat)) : Nat :=
  product (terms.map (fun term => term.1 ^ (2 * term.2)))

def halfPowerProduct (terms : List (Nat × Nat)) : Nat :=
  product (terms.map (fun term => term.1 ^ term.2))

theorem even_power_product_square (terms : List (Nat × Nat)) :
    evenPowerProduct terms = halfPowerProduct terms * halfPowerProduct terms := by
  unfold evenPowerProduct halfPowerProduct
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    simp only [List.map_cons, product]
    rw [even_exponent_square, ih]
    ac_rfl

end CertifiedSieve.Relations

#print axioms CertifiedSieve.Relations.congruent_mul
#print axioms CertifiedSieve.Relations.products_congruent
#print axioms CertifiedSieve.Relations.product_of_squares
#print axioms CertifiedSieve.Relations.combine_square_relations
#print axioms CertifiedSieve.Relations.even_exponent_square
#print axioms CertifiedSieve.Relations.even_power_product_square
