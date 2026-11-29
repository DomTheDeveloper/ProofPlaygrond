module

public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Nth

/-! Products of uniform sunflower-free families and their squarefree integer encodings. -/

@[expose] public section
namespace GcdBlocks

variable {α : Type*} [DecidableEq α]

/-- An indexed list of distinct members with equal pairwise intersections. -/
def HasSunflower (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ f : Fin r → Finset α, Function.Injective f ∧ (∀ i, f i ∈ F) ∧
    ∃ K : Finset α, ∀ i j, i ≠ j → f i ∩ f j = K

/-- An indexed list of distinct members with equal pairwise gcds. -/
def HasGcdSubset (r : ℕ) (A : Finset ℕ) : Prop :=
  ∃ a : Fin r → ℕ, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
    ∃ d : ℕ, ∀ i j, i ≠ j → (a i).gcd (a j) = d

private theorem coordinate_constant {r k : ℕ} {F : Finset (Finset α)}
    (uniform : ∀ E ∈ F, E.card = k) (free : ¬ HasSunflower r F)
    (e : Fin r → Finset α) (hem : ∀ i, e i ∈ F)
    (K : Finset α) (hK : ∀ i j, i ≠ j → e i ∩ e j = K) :
    ∀ i j, e i = e j := by
  classical
  by_cases hinj : Function.Injective e
  · exact (free ⟨e, hinj, hem, K, hK⟩).elim
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, e a = e b ∧ a ≠ b := by
    by_contra absent
    apply hinj
    intro a b eq
    by_contra different
    exact absent ⟨a,b,eq,different⟩
  have hcore : e a = K := by simpa [← hab] using hK a b hne
  have all_eq (i : Fin r) : e a = e i := by
    by_cases hai : a = i
    · rw [hai]
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hh : x ∈ e a ∩ e i := by rw [hK a i hai, ← hcore]; exact hx
        exact (Finset.mem_inter.mp hh).2
      · rw [uniform _ (hem i), uniform _ (hem a)]
  exact fun i j => (all_eq i).symm.trans (all_eq j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A word selects one member of the template in each disjoint block. -/
def blockSet (F : Finset (Finset α)) (w : ι → F) : Finset (Σ _ : ι, α) :=
  Finset.univ.sigma fun t => (w t).val

def blockFamily (ι : Type*) [Fintype ι] [DecidableEq ι] (F : Finset (Finset α)) :
    Finset (Finset (Σ _ : ι, α)) := Finset.univ.image (blockSet (ι := ι) F)

omit [DecidableEq α] [DecidableEq ι] in
private theorem blockSet_injective (F : Finset (Finset α)) :
    Function.Injective (blockSet (ι := ι) F) := by
  intro w v h
  funext t
  apply Subtype.ext
  ext a
  simpa [blockSet] using Finset.ext_iff.mp h ⟨t, a⟩

theorem block_card (F : Finset (Finset α)) :
    (blockFamily ι F).card = F.card ^ Fintype.card ι := by
  rw [blockFamily, Finset.card_image_of_injective _ (blockSet_injective F)]
  simp

theorem block_uniform {k : ℕ} {F : Finset (Finset α)} (uniform : ∀ E ∈ F, E.card = k) :
    ∀ S ∈ blockFamily ι F, S.card = Fintype.card ι * k := by
  intro S hS
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  simp [blockSet, Finset.card_sigma, uniform _ (Subtype.property _)]

/-- A sunflower in the block product would project to a sunflower in a nonconstant coordinate. -/
theorem block_free {r k : ℕ} (hr : 2 ≤ r) {F : Finset (Finset α)}
    (uniform : ∀ E ∈ F, E.card = k) (free : ¬ HasSunflower r F) :
    ¬ HasSunflower r (blockFamily ι F) := by
  rintro ⟨f, hinj, hm, K, hK⟩
  have witnesses (i : Fin r) : ∃ w : ι → F, blockSet F w = f i := by
    simpa [blockFamily] using hm i
  choose w hw using witnesses
  have same (t : ι) : ∀ i j, (w i t).val = (w j t).val := by
    let inc : α ↪ (Σ _ : ι, α) := ⟨fun a => ⟨t, a⟩,
      fun _ _ e => congrArg (fun z : (Σ _ : ι, α) => z.2) e⟩
    apply coordinate_constant uniform free (fun i => (w i t).val) (fun i => (w i t).property)
      (K.preimage inc inc.injective.injOn)
    intro i j hij
    ext a
    rw [Finset.mem_inter, Finset.mem_preimage]
    have eqSets : blockSet F (w i) ∩ blockSet F (w j) = K := by rw [hw, hw, hK i j hij]
    change (a ∈ (w i t).val ∧ a ∈ (w j t).val) ↔ (⟨t, a⟩ : Σ _ : ι, α) ∈ K
    simpa [blockSet] using (Finset.ext_iff.mp eqSets ⟨t, a⟩)
  have all_words (i j : Fin r) : w i = w j := funext fun t => Subtype.ext (same t i j)
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij := hinj ((hw i).symm.trans ((congrArg (blockSet F) (all_words i j)).trans (hw j)))
  have : (0 : ℕ) = 1 := congrArg Fin.val hij
  omega

/-- Product of the prime labels on one set. -/
def primeValue (lab : α ↪ ℕ) (E : Finset α) : ℕ := ∏ p ∈ E.map lab, p

omit [DecidableEq α] in
private theorem primes_of_labels (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) (E : Finset α) :
    ∀ p ∈ E.map lab, p.Prime := by
  rintro p h
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
  exact hp a

omit [DecidableEq α] in
private theorem value_factors (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) (E : Finset α) :
    (primeValue lab E).primeFactors = E.map lab :=
  Nat.primeFactors_prod (primes_of_labels lab hp E)

omit [DecidableEq α] in
private theorem value_nonzero (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) (E : Finset α) :
    primeValue lab E ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ h => (primes_of_labels lab hp E _ h).ne_zero

omit [DecidableEq α] in
theorem value_squarefree (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) (E : Finset α) :
    Squarefree (primeValue lab E) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p h q j hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (primes_of_labels lab hp E p h) (primes_of_labels lab hp E q j)).mpr hne)
  · exact fun p h => (primes_of_labels lab hp E p h).squarefree

omit [DecidableEq α] in
theorem value_injective (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) :
    Function.Injective (primeValue lab) := by
  intro S T h
  have hst := congrArg Nat.primeFactors h
  rw [value_factors lab hp, value_factors lab hp] at hst
  exact Finset.map_injective lab hst

theorem free_prime_image {r : ℕ} {F : Finset (Finset α)} (free : ¬ HasSunflower r F)
    (lab : α ↪ ℕ) (hp : ∀ x, (lab x).Prime) :
    ¬ HasGcdSubset r (F.image (primeValue lab)) := by
  rintro ⟨g, ginj, gm, d, hd⟩
  have hg (i : Fin r) : ∃ E ∈ F, primeValue lab E = g i := Finset.mem_image.mp (gm i)
  choose e he heval using hg
  apply free
  refine ⟨e, fun i j hij => ginj ((heval i).symm.trans ((congrArg (primeValue lab) hij).trans
    (heval j))), he, d.primeFactors.preimage lab lab.injective.injOn, ?_⟩
  intro i j hij
  have h : (primeValue lab (e i)).gcd (primeValue lab (e j)) = d := by rw [heval, heval, hd i j hij]
  have hf := congrArg Nat.primeFactors h
  rw [Nat.primeFactors_gcd (value_nonzero lab hp _) (value_nonzero lab hp _),
    value_factors lab hp, value_factors lab hp] at hf
  ext a
  simpa using Finset.ext_iff.mp hf (lab a)

/-- Relabel a finite ground set using distinct primes. -/
noncomputable def primeLabel (V : Type*) [Fintype V] : V ↪ ℕ where
  toFun v := Nat.nth Nat.Prime ((Fintype.equivFin V) v).val
  inj' := fun _ _ h => (Fintype.equivFin V).injective
    (Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) h))

theorem primeLabel_prime {V : Type*} [Fintype V] (v : V) : (primeLabel V v).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

/-- The six choices are the edges of two vertex-disjoint triangles. -/
def six : Finset (Finset (Fin 6)) := {{0,1}, {0,2}, {1,2}, {3,4}, {3,5}, {4,5}}

theorem six_card : six.card = 6 := by decide

theorem six_uniform : ∀ E ∈ six, E.card = 2 := by decide

set_option maxRecDepth 16384 in
theorem six_free : ¬ HasSunflower 3 six := by
  have cert : ∀ a ∈ six, ∀ b ∈ six, ∀ c ∈ six, a ≠ b → a ≠ c → b ≠ c →
      ¬ (a ∩ b = a ∩ c ∧ a ∩ b = b ∩ c) := by decide
  rintro ⟨f, hi, hm, K, h⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  exact cert _ (hm 0) _ (hm 1) _ (hm 2) (fun e => h01 (hi e)) (fun e => h02 (hi e))
    (fun e => h12 (hi e)) ⟨(h _ _ h01).trans (h _ _ h02).symm, (h _ _ h01).trans (h _ _ h12).symm⟩

private theorem primeLabel_le {V : Type*} [Fintype V] (v : V) :
    primeLabel V v ≤ Nat.nth Nat.Prime (Fintype.card V - 1) := by
  apply Nat.nth_monotone Nat.infinite_setOfPred_prime
  have h := ((Fintype.equivFin V) v).isLt
  omega

omit [DecidableEq α] in
private theorem value_le_pow {B : ℕ} (lab : α ↪ ℕ) (bound : ∀ x, lab x ≤ B) (E : Finset α) :
    primeValue lab E ≤ B ^ E.card := by
  calc
    _ ≤ ∏ _p ∈ E.map lab, B := by
      first | apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
            | apply Finset.prod_le_prod
      intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp
      exact bound x
    _ = _ := by simp

/-- A sunflower-free template gives squarefree integers of controlled size in every block power.
The index of the first prime in `Nat.nth` is zero. -/
theorem template_bound [Fintype α] {r k : ℕ} (hr : 2 ≤ r) (F : Finset (Finset α))
    (uniform : ∀ E ∈ F, E.card = k) (free : ¬ HasSunflower r F) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = F.card ^ m ∧ (∀ n ∈ A, Squarefree n ∧
      n.primeFactors.card = k * m ∧
      n ≤ Nat.nth Nat.Prime (m * Fintype.card α - 1) ^ (k * m)) ∧ ¬ HasGcdSubset r A := by
  let lab := primeLabel (Σ _ : Fin m, α)
  have hp : ∀ v, (lab v).Prime := primeLabel_prime
  let T := blockFamily (Fin m) F
  refine ⟨T.image (primeValue lab), ?_, ?_,
    free_prime_image (block_free (ι := Fin m) hr uniform free) lab hp⟩
  · rw [Finset.card_image_of_injective _ (value_injective lab hp)]
    exact (block_card (ι := Fin m) F).trans (by rw [Fintype.card_fin])
  · intro n hn
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hn
    have hsize : E.card = k * m := by
      simpa [Nat.mul_comm] using block_uniform (ι := Fin m) uniform E hE
    refine ⟨value_squarefree lab hp E, ?_, ?_⟩
    · rw [value_factors lab hp, Finset.card_map, hsize]
    · have h := value_le_pow lab (fun x => primeLabel_le x) E
      simpa [hsize] using h

/-- The two-triangle obstruction gives six choices per block for every number of blocks. -/
theorem six_power_obstruction (m : ℕ) : ∃ A : Finset ℕ,
    A.card = 6 ^ m ∧ (∀ n ∈ A, Squarefree n ∧ n.primeFactors.card = 2 * m ∧
      n ≤ Nat.nth Nat.Prime (m * 6 - 1) ^ (2 * m)) ∧ ¬ HasGcdSubset 3 A := by
  simpa only [six_card, Fintype.card_fin] using
    template_bound (by decide) six six_uniform six_free m

end GcdBlocks
