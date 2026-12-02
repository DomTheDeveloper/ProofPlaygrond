import Std

set_option autoImplicit false

/-!
# Prime arithmetic for the exact two-path theorem

Byline: Dom the Developer

This standard-library-only file proves existence and uniqueness of a factor
certificate, not a polynomial-time method for finding that certificate.
`IsPrime` is the usual divisor definition. Its Euclid property is proved below,
not included as an extra assumption. Prime squares are included.
-/

namespace BitRouteCore

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Semiprimes include squares of primes. -/
def IsSemiprime (N : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p * q = N

/-- Sorting removes the irrelevant symmetry `(p,q)` versus `(q,p)`. -/
def CanonicalFactors (N : Nat) (pq : Nat × Nat) : Prop :=
  IsPrime pq.1 ∧ IsPrime pq.2 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = N

theorem prime_irreducible {p : Nat} (hp : IsPrime p)
    (a b : Nat) (h : p = a * b) : a = 1 ∨ b = 1 := by
  rcases hp.2 a ⟨b, h⟩ with ha | ha
  · exact Or.inl ha
  · have he : p * 1 = p * b := by simpa [ha] using h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he).symm

/-- Euclid's lemma, derived from the divisor definition using gcd. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · have hb : p ∣ Nat.gcd (p * b) (a * b) :=
      Nat.dvd_gcd ⟨b, rfl⟩ hab
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hb
    exact Or.inr hb
  · have ha := Nat.gcd_dvd_right p a
    rw [hg] at ha
    exact Or.inl ha

theorem factor_options {p q a b : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (he : p * q = a * b) : a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  have hd : p ∣ a * b := ⟨q, he.symm⟩
  have hpos : 0 < p := by have := hp.1; omega
  rcases prime_dvd_mul hp hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hq' : q = k * b :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq k b hq' with h | h
    · subst k; simp at hk; omega
    · subst b; simp at he; omega
  · have hq' : q = a * k :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq a k hq' with h | h
    · exact Or.inl h
    · subst k; simp at hq'; omega

/-- Every ordered proper factor pair of a semiprime is the same pair.
Unlike a squarefree-only statement, this allows `p = q`. -/
theorem ordered_factor_unique {p q u v : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≤ q)
    (hu : 1 < u) (huv : u ≤ v) (he : p * q = u * v) :
    u = p ∧ v = q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  rcases factor_options hp hq he with h | h | h | h
  · omega
  · subst u
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hpp he).symm⟩
  · subst u
    have h' : q * p = q * v := by rw [Nat.mul_comm q p]; exact he
    have hh := Nat.eq_of_mul_eq_mul_left hqq h'
    omega
  · have h' : (p * q) * 1 = (p * q) * v := by simpa [h] using he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) h'
    omega

theorem canonical_factors_unique {N : Nat} {a b : Nat × Nat}
    (ha : CanonicalFactors N a) (hb : CanonicalFactors N b) : a = b := by
  have h := ordered_factor_unique ha.1 ha.2.1 ha.2.2.1
    hb.1.1 hb.2.2.1 (ha.2.2.2.trans hb.2.2.2.symm)
  exact Prod.ext h.1.symm h.2.symm

theorem canonical_factors_exist {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq := by
  obtain ⟨p, q, hp, hq, he⟩ := hN
  by_cases hord : p ≤ q
  · exact ⟨(p, q), hp, hq, hord, he⟩
  · exact ⟨(q, p), hq, hp, by omega, by simpa [Nat.mul_comm] using he⟩

/-- A unique certificate is an existence theorem, not an efficient selector. -/
theorem canonical_factors_exist_unique {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq ∧
      ∀ rs : Nat × Nat, CanonicalFactors N rs → rs = pq := by
  obtain ⟨pq, hpq⟩ := canonical_factors_exist hN
  exact ⟨pq, hpq, fun rs hrs => canonical_factors_unique hrs hpq⟩



end BitRouteCore

/-!
# Finite reversible encoding of descending prime pairs

Byline: Dom the Developer

Every finite injection extends to a permutation of its ambient word space.
This file proves the extension directly using reversible swaps and specializes
it to packed prime pairs with p > q. The existence theorem makes no claim about
polynomial circuit size, graph construction time, or efficient inverse lookup.

The proof uses Lean's standard library only. The permutation construction below
is a mathematical existence proof; its noncomputable enumeration uses classical
decidability for the unbounded divisor definition of primality.
-/

namespace PrimePermutation

open BitRouteCore

/-- A permutation described by mutually inverse total functions. -/
structure Permutation (α : Type) where
  forward : α → α
  backward : α → α
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ x, forward (backward x) = x

theorem Permutation.forward_injective {α : Type} (σ : Permutation α) :
    Function.Injective σ.forward := by
  intro x y h
  have he := congrArg σ.backward h
  simpa only [σ.backward_forward] using he

def identity (α : Type) : Permutation α where
  forward := fun x => x
  backward := fun x => x
  backward_forward := fun _ => rfl
  forward_backward := fun _ => rfl

/-- Exchange exactly two labels, allowing the two labels to be equal. -/
def swap {α : Type} [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

theorem swap_left {α : Type} [DecidableEq α] (a b : α) :
    swap a b a = b := by simp [swap]

theorem swap_twice {α : Type} [DecidableEq α] (a b x : α) :
    swap a b (swap a b x) = x := by
  by_cases hab : a = b
  · subst b
    by_cases hxa : x = a <;> simp [swap, hxa]
  · by_cases hxa : x = a
    · subst x
      simp [swap, Ne.symm hab]
    · by_cases hxb : x = b
      · subst x
        simp [swap, Ne.symm hab]
      · simp [swap, hxa, hxb]

def afterSwap {α : Type} [DecidableEq α] (σ : Permutation α) (a b : α) :
    Permutation α where
  forward := fun x => swap a b (σ.forward x)
  backward := fun x => σ.backward (swap a b x)
  backward_forward := by
    intro x
    rw [swap_twice, σ.backward_forward]
  forward_backward := by
    intro x
    rw [σ.forward_backward, swap_twice]

/-- Two injective labelings of a finite list are related by a permutation.
The ambient type need not itself be finite. Duplicate list entries are allowed. -/
theorem extend_finite_labelings {α β : Type} [DecidableEq β]
    (xs : List α) (f g : α → β) :
    (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
    (∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y) →
    ∃ σ : Permutation β, ∀ x ∈ xs, σ.forward (f x) = g x := by
  induction xs with
  | nil =>
    intro _ _
    exact ⟨identity β, by simp⟩
  | cons a xs ih =>
    intro hf hg
    have hf' : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := by
      intro x hx y hy h
      exact hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h
    have hg' : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y := by
      intro x hx y hy h
      exact hg x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h
    obtain ⟨σ, hσ⟩ := ih hf' hg'
    refine ⟨afterSwap σ (σ.forward (f a)) (g a), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst x
      exact swap_left _ _
    · by_cases hxa : x = a
      · subst x
        exact swap_left _ _
      · have hfne : f x ≠ f a := by
          intro h
          exact hxa (hf x (List.mem_cons_of_mem a hx) a (by simp) h)
        have hgne : g x ≠ g a := by
          intro h
          exact hxa (hg x (List.mem_cons_of_mem a hx) a (by simp) h)
        have hun : g x ≠ σ.forward (f a) := by
          intro h
          exact hfne (σ.forward_injective ((hσ x hx).trans h))
        simp [afterSwap, hσ x hx, swap, hun, hgne]

/-- Descending distinct prime operands, each fitting in one base-b field. -/
def ValidPair {b : Nat} (x : Fin b × Fin b) : Prop :=
  IsPrime x.1.val ∧ IsPrime x.2.val ∧ x.2.val < x.1.val

abbrev PrimePair (b : Nat) := {x : Fin b × Fin b // ValidPair x}

def allPairs (b : Nat) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap (fun p => (List.finRange b).map (fun q => (p, q)))

theorem mem_allPairs {b : Nat} (x : Fin b × Fin b) : x ∈ allPairs b := by
  apply List.mem_flatMap.mpr
  refine ⟨x.1, List.mem_finRange _, ?_⟩
  exact List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩

noncomputable def primePairs (b : Nat) : List (PrimePair b) := by
  classical
  let xs := (allPairs b).filter (fun x => decide (ValidPair x))
  exact xs.attachWith ValidPair (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)

theorem mem_primePairs {b : Nat} (x : PrimePair b) : x ∈ primePairs b := by
  classical
  simp only [primePairs, List.mem_attachWith, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_allPairs x.val, x.property⟩

abbrev Word (b : Nat) := Fin (b * b)

def packed {b : Nat} (x : PrimePair b) : Word b :=
  ⟨b * x.val.1.val + x.val.2.val, by
    have h₁ := Nat.add_lt_add_left x.val.2.isLt (b * x.val.1.val)
    have h₂ := Nat.mul_le_mul_left b (Nat.succ_le_of_lt x.val.1.isLt)
    simp only [Nat.mul_succ] at h₂
    omega⟩

def product {b : Nat} (x : PrimePair b) : Word b :=
  ⟨x.val.1.val * x.val.2.val, by
    have hb : 0 < b := Nat.zero_lt_of_lt x.val.1.isLt
    have h₁ := Nat.mul_lt_mul_of_pos_right x.val.1.isLt hb
    have h₂ := Nat.mul_le_mul_left x.val.1.val (Nat.le_of_lt x.val.2.isLt)
    omega⟩

theorem packed_div {b : Nat} (x : PrimePair b) :
    (packed x).val / b = x.val.1.val := by
  have hb : 0 < b := Nat.zero_lt_of_lt x.val.1.isLt
  simp [packed, Nat.mul_add_div hb, Nat.div_eq_of_lt x.val.2.isLt]

theorem packed_mod {b : Nat} (x : PrimePair b) :
    (packed x).val % b = x.val.2.val := by
  simp [packed, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt x.val.2.isLt]

theorem packed_injective (b : Nat) : Function.Injective (@packed b) := by
  intro x y h
  have hp := congrArg (fun w : Word b => w.val / b) h
  have hq := congrArg (fun w : Word b => w.val % b) h
  rw [packed_div, packed_div] at hp
  rw [packed_mod, packed_mod] at hq
  exact Subtype.ext (Prod.ext (Fin.ext hp) (Fin.ext hq))

/-- Unique prime factorization with the requested p > q convention. -/
theorem descending_prime_pair_unique {p q r s : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hqp : q < p)
    (_hr : IsPrime r) (hs : IsPrime s) (hsr : s < r)
    (he : p * q = r * s) : p = r ∧ q = s := by
  have he' : q * p = s * r := by simpa [Nat.mul_comm] using he
  have hh := ordered_factor_unique hq hp (Nat.le_of_lt hqp)
    hs.1 (Nat.le_of_lt hsr) he'
  exact ⟨hh.2.symm, hh.1.symm⟩

theorem product_injective (b : Nat) : Function.Injective (@product b) := by
  intro x y h
  have he : x.val.1.val * x.val.2.val = y.val.1.val * y.val.2.val :=
    congrArg Fin.val h
  obtain ⟨hp, hq⟩ := descending_prime_pair_unique
    x.property.1 x.property.2.1 x.property.2.2
    y.property.1 y.property.2.1 y.property.2.2 he
  exact Subtype.ext (Prod.ext (Fin.ext hp) (Fin.ext hq))

/-- Every prescribed multiplication edge strictly decreases its word label. -/
theorem prescribed_edge_decreases {b : Nat} (x : PrimePair b) :
    (product x).val < (packed x).val := by
  have hp : 0 < x.val.1.val := by have := x.property.1.1; omega
  have h := Nat.mul_lt_mul_of_pos_left x.val.2.isLt hp
  change x.val.1.val * x.val.2.val < b * x.val.1.val + x.val.2.val
  rw [Nat.mul_comm b x.val.1.val]
  omega

/-- A single permutation works for every eligible pair at the chosen width.
No extra word coordinates occur. The theorem includes the correct inverse. -/
theorem exists_prime_permutation (b : Nat) :
    ∃ σ : Permutation (Word b), ∀ x : PrimePair b,
      σ.forward (packed x) = product x ∧
      σ.backward (product x) = packed x := by
  obtain ⟨σ, hσ⟩ := extend_finite_labelings (primePairs b) (@packed b) (@product b)
    (fun x _ y _ h => packed_injective b h)
    (fun x _ y _ h => product_injective b h)
  refine ⟨σ, ?_⟩
  intro x
  have hf := hσ x (mem_primePairs x)
  refine ⟨hf, ?_⟩
  rw [← hf, σ.backward_forward]

/-- In base 2^n the same construction uses exactly the original 2n-bit space. -/
theorem all_width_reversible_prime_multiplication (n : Nat) :
    ∃ σ : Permutation (Word (2 ^ n)), ∀ x : PrimePair (2 ^ n),
      σ.forward (packed x) = product x ∧
      σ.backward (product x) = packed x :=
  exists_prime_permutation (2 ^ n)

/-- Splitting the inverse word recovers both descending prime operands. -/
theorem inverse_recovers_both_fields {b : Nat} (σ : Permutation (Word b))
    (hσ : ∀ x : PrimePair b, σ.forward (packed x) = product x)
    (x : PrimePair b) :
    (σ.backward (product x)).val / b = x.val.1.val ∧
    (σ.backward (product x)).val % b = x.val.2.val := by
  have hi : σ.backward (product x) = packed x := by
    rw [← hσ x, σ.backward_forward]
  rw [hi]
  exact ⟨packed_div x, packed_mod x⟩

/-- The ambient word space has exactly 2^(2*n) labels. -/
theorem word_space_size (n : Nat) : (2 ^ n) * (2 ^ n) = 2 ^ (2 * n) := by
  rw [Nat.two_mul, Nat.pow_add]

/-- N-only inverse specification, universally quantified over every promised
product N and its descending prime factors. This is an existence theorem. -/
theorem recovery_for_every_promised_input (b : Nat) :
    ∃ σ : Permutation (Word b), ∀ N : Word b, ∀ p q : Fin b,
      IsPrime p.val → IsPrime q.val → q.val < p.val →
      N.val = p.val * q.val →
      (σ.backward N).val / b = p.val ∧
      (σ.backward N).val % b = q.val := by
  obtain ⟨σ, hσ⟩ := exists_prime_permutation b
  refine ⟨σ, ?_⟩
  intro N p q hp hq hqp hN
  let x : PrimePair b := ⟨(p, q), hp, hq, hqp⟩
  have he : N = product x := Fin.ext hN
  rw [he]
  exact inverse_recovers_both_fields σ (fun y => (hσ y).1) x

#print axioms descending_prime_pair_unique
#print axioms extend_finite_labelings
#print axioms product_injective
#print axioms exists_prime_permutation
#print axioms all_width_reversible_prime_multiplication
#print axioms inverse_recovers_both_fields
#print axioms recovery_for_every_promised_input

end PrimePermutation
