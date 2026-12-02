import PrimeProductProofs.Packing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.EquivFin

/-! Encoding a finite set of primes by its product preserves complete
pairwise intersection patterns. -/

namespace PrimeProductProofs.Packing

def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem factors_primeProduct {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (primeProduct s).primeFactors = s := Nat.primeFactors_prod hs

theorem primeProduct_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (primeProduct s) := by
  unfold primeProduct
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hs p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)

theorem primeProduct_gcd {s t : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) :
    (primeProduct s).gcd (primeProduct t) = primeProduct (s ∩ t) := by
  have h := primeProduct_squarefree hs
  have h' := primeProduct_squarefree ht
  have sq := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left (primeProduct s) (primeProduct t)) h
  have eq := Nat.prod_primeFactors_of_squarefree sq
  rw [Nat.primeFactors_gcd h.ne_zero h'.ne_zero, factors_primeProduct hs,
    factors_primeProduct ht] at eq
  exact eq.symm

theorem constantIntersection_iff_constantGcd {I : Type*} (edges : I → Finset ℕ)
    (hprime : ∀ i p, p ∈ edges i → p.Prime) (s : Finset I) :
    ConstantIntersection (fun i p => p ∈ edges i) s ↔
      ∃ g : ℕ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (primeProduct (edges i)).gcd (primeProduct (edges j)) = g := by
  constructor
  · rintro ⟨core, hcore⟩
    by_cases h : 1 < s.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
      refine ⟨primeProduct (edges a ∩ edges b), ?_⟩
      intro i hi j hj hij
      rw [primeProduct_gcd (hprime i) (hprime j)]
      apply congrArg primeProduct
      ext p
      simp only [Finset.mem_inter]
      exact (hcore i hi j hj hij p).trans (hcore a ha b hb hab p).symm
    · refine ⟨1, fun i hi j hj hij => ?_⟩
      exact False.elim (hij (Finset.card_le_one.mp (by omega : s.card ≤ 1) i hi j hj))
  · rintro ⟨g, hg⟩
    refine ⟨fun p => p ∈ g.primeFactors, ?_⟩
    intro i hi j hj hij p
    change (p ∈ edges i ∧ p ∈ edges j) ↔ p ∈ g.primeFactors
    rw [← hg i hi j hj hij, Nat.primeFactors_gcd (primeProduct_squarefree (hprime i)).ne_zero
      (primeProduct_squarefree (hprime j)).ne_zero, factors_primeProduct (hprime i),
      factors_primeProduct (hprime j), Finset.mem_inter]

def paddedEdge {m : ℕ} {V : Type*} (edges : Fin m → Finset V) :
    Fin m ⊕ Fin (m+1) → Finset (V ⊕ (Fin (m+1) × Fin 3))
  | .inl i => (edges i).map .inl
  | .inr j => (Finset.univ : Finset (Fin 3)).map
      ⟨fun a => Sum.inr (j,a), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

theorem mem_paddedEdge {m : ℕ} {V : Type*} (edges : Fin m → Finset V) (i v) :
    v ∈ paddedEdge edges i ↔ padded (fun i x => x ∈ edges i) i v := by
  cases i with
  | inl i => cases v <;> simp [paddedEdge, padded, Finset.mem_map]
  | inr j =>
    cases v with
    | inl v => simp [paddedEdge, padded, Finset.mem_map]
    | inr v =>
      obtain ⟨k,a⟩ := v
      constructor
      · intro hv
        obtain ⟨b, _, h⟩ := Finset.mem_map.mp hv
        change (Sum.inr (j,b) : V ⊕ (Fin (m+1) × Fin 3)) = .inr (k,a) at h
        exact (congrArg Prod.fst (Sum.inr.inj h)).symm
      · rintro rfl
        exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩

theorem paddedEdge_card {m : ℕ} {V : Type*} (edges : Fin m → Finset V)
    (he : ∀ i, (edges i).card = 3) (i) : (paddedEdge edges i).card = 3 := by
  cases i <;> simp [paddedEdge, he]

private theorem map_core {I V : Type*} (edges : I → Finset V) (lab : V ↪ ℕ) (s : Finset I) :
    ConstantIntersection (fun i v => v ∈ edges i) s ↔
      ConstantIntersection (fun i p => p ∈ (edges i).map lab) s := by
  constructor
  · rintro ⟨core, h⟩
    refine ⟨fun p => ∃ v, lab v = p ∧ core v, ?_⟩
    intro i hi j hj hij p
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨v, rfl, (h i hi j hj hij v).mp ⟨hv, (Finset.mem_map' lab).mp hb⟩⟩
    · rintro ⟨v, rfl, hv⟩
      obtain ⟨ha,hb⟩ := (h i hi j hj hij v).mpr hv
      exact ⟨(Finset.mem_map' lab).mpr ha, (Finset.mem_map' lab).mpr hb⟩
  · rintro ⟨core, h⟩
    refine ⟨fun v => core (lab v), ?_⟩
    intro i hi j hj hij v
    simpa only [Finset.mem_map'] using h i hi j hj hij (lab v)

def paddedProduct {m : ℕ} {V : Type*} (edges : Fin m → Finset V)
    (lab : V ⊕ (Fin (m+1) × Fin 3) ↪ ℕ) (i : Fin m ⊕ Fin (m+1)) : ℕ :=
  primeProduct ((paddedEdge edges i).map lab)

theorem paddedProduct_factors {m : ℕ} {V : Type*} (edges : Fin m → Finset V)
    (lab : V ⊕ (Fin (m+1) × Fin 3) ↪ ℕ) (hprime : ∀ v, (lab v).Prime) (i) :
    (paddedProduct edges lab i).primeFactors = (paddedEdge edges i).map lab := by
  apply factors_primeProduct
  intro p hp
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp
  exact hprime v

theorem three_prime_outputs {m : ℕ} {V : Type*} (edges : Fin m → Finset V)
    (he : ∀ i, (edges i).card = 3) (lab : V ⊕ (Fin (m+1) × Fin 3) ↪ ℕ)
    (hprime : ∀ v, (lab v).Prime) (i) :
    Squarefree (paddedProduct edges lab i) ∧ (paddedProduct edges lab i).primeFactors.card = 3 := by
  refine ⟨primeProduct_squarefree ?_, ?_⟩
  · intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp
    exact hprime v
  · rw [paddedProduct_factors edges lab hprime, Finset.card_map, paddedEdge_card edges he]

/-- Distinct input sets give distinct output integers, including the padding. -/
theorem paddedProduct_injective {m : ℕ} {V : Type*} (edges : Fin m → Finset V)
    (he : Function.Injective edges) (lab : V ⊕ (Fin (m+1) × Fin 3) ↪ ℕ)
    (hprime : ∀ v, (lab v).Prime) : Function.Injective (paddedProduct edges lab) := by
  intro i j hij
  have h := congrArg Nat.primeFactors hij
  rw [paddedProduct_factors edges lab hprime, paddedProduct_factors edges lab hprime] at h
  have heq := Finset.map_injective lab h
  have same (v) := (mem_paddedEdge edges i v).symm.trans
    ((Finset.ext_iff.mp heq v).trans (mem_paddedEdge edges j v))
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      apply congrArg Sum.inl
      apply he
      ext v
      exact same (.inl v)
    | inr b => exact False.elim ((same (.inr (b,0))).mpr rfl)
  | inr a =>
    cases j with
    | inl b => exact False.elim ((same (.inr (a,0))).mp rfl)
    | inr b => exact congrArg Sum.inr ((same (.inr (a,0))).mp rfl)

/-- Every finite vertex set can use distinct primes. -/
noncomputable def primeLabel (V : Type*) [Fintype V] : V ↪ ℕ where
  toFun v := Nat.nth Nat.Prime ((Fintype.equivFin V) v).val
  inj' := fun _ _ h => (Fintype.equivFin V).injective
    (Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) h))

theorem primeLabel_prime {V : Type*} [Fintype V] (v : V) : (primeLabel V v).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

/-- With any injective prime labeling, the padded integers have a large
constant-gcd selection exactly when the original sets have a large matching. -/
theorem matching_iff_constantGcd {m t : ℕ} (ht : 0 < t) {V : Type*} (edges : Fin m → Finset V)
    (lab : V ⊕ (Fin (m+1) × Fin 3) ↪ ℕ) (hprime : ∀ v, (lab v).Prime) :
    (∃ s : Finset (Fin m), t ≤ s.card ∧ DisjointSelection (fun i v => v ∈ edges i) s) ↔
      ∃ s : Finset (Fin m ⊕ Fin (m+1)), t + (m+1) ≤ s.card ∧
        ∃ g : ℕ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
          (paddedProduct edges lab i).gcd (paddedProduct edges lab j) = g := by
  rw [padding_iff ht]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  have sameEdge : (padded (fun i v => v ∈ edges i)) = (fun i v => v ∈ paddedEdge edges i) :=
    funext fun i => funext fun v => propext (mem_paddedEdge edges i v).symm
  rw [sameEdge, map_core (paddedEdge edges) lab s]
  apply constantIntersection_iff_constantGcd
  intro i p hp
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp
  exact hprime v

private theorem select_image {I : Type*} [Fintype I] (value : I → ℕ)
    (hinj : Function.Injective value) (r : ℕ) :
    (∃ s : Finset I, r ≤ s.card ∧ ∃ g, ∀ i ∈ s, ∀ j ∈ s,
      i ≠ j → (value i).gcd (value j) = g) ↔
    ∃ a ⊆ Finset.univ.image value, r ≤ a.card ∧ ∃ g,
      (a : Set ℕ).Pairwise (fun x y => x.gcd y = g) := by
  classical
  constructor
  · rintro ⟨s, hsize, g, hg⟩
    refine ⟨s.image value, Finset.image_subset_image (Finset.subset_univ _), ?_, g, ?_⟩
    · simpa only [Finset.card_image_of_injective _ hinj] using hsize
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hg i hi j hj (fun eq => hxy (congrArg value eq))
  · rintro ⟨a, ha, hsize, g, hg⟩
    let s := Finset.univ.filter fun i => value i ∈ a
    have hs : s.image value = a := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (ha hx)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
    have card : s.card = a.card := by rw [← hs, Finset.card_image_of_injective _ hinj]
    refine ⟨s, card ▸ hsize, g, ?_⟩
    intro i hi j hj hij
    exact hg (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (fun h => hij (hinj h))

/-- Every finite family of m distinct triples gives 2m+1 distinct squarefree
three-prime products. The equivalence holds simultaneously at every positive
target size, and its right side quantifies over sets of actual integers. -/
theorem three_prime_reduction {m : ℕ} {V : Type*} [Fintype V] (edges : Fin m → Finset V)
    (hinj : Function.Injective edges) (hthree : ∀ i, (edges i).card = 3) :
    ∃ u : Finset ℕ, u.card = m + (m+1) ∧
      (∀ n ∈ u, Squarefree n ∧ n.primeFactors.card = 3) ∧
      ∀ t : ℕ, 0 < t →
        ((∃ s : Finset (Fin m), t ≤ s.card ∧ DisjointSelection (fun i v => v ∈ edges i) s) ↔
          ∃ a ⊆ u, t + (m+1) ≤ a.card ∧ ∃ g, (a : Set ℕ).Pairwise (fun x y => x.gcd y = g)) := by
  classical
  let lab := primeLabel (V ⊕ (Fin (m+1) × Fin 3))
  let value := paddedProduct edges lab
  have hval : Function.Injective value := paddedProduct_injective edges hinj lab primeLabel_prime
  refine ⟨Finset.univ.image value, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hval, Fintype.card_sum]
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact three_prime_outputs edges hthree lab primeLabel_prime i
  · intro t ht
    exact (matching_iff_constantGcd ht edges lab primeLabel_prime).trans (select_image value hval _)

end PrimeProductProofs.Packing
