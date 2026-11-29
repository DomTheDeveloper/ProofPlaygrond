module

public import GcdBlocks
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Pairing

/-! Exact transfer between equal-GCD and sunflower obstructions of prescribed rank.
The first four prime-layer lemmas are adapted from Kenta Kitamura's Erdos535/Encoding.lean
(Apache 2.0). -/

@[expose] public section
namespace SunflowerResearch
open Finset ArithmeticFunction
open scoped Omega

abbrev Layer := Σ _ : ℕ, ℕ

def layers (n : ℕ) : Finset Layer :=
  n.factorization.support.sigma fun p => Icc 1 (n.factorization p)

theorem mem_layers (n p j : ℕ) :
    (⟨p,j⟩ : Layer) ∈ layers n ↔ 1 ≤ j ∧ j ≤ n.factorization p := by
  rw [layers, mem_sigma, mem_Icc, Finsupp.mem_support_iff]
  change (n.factorization p ≠ 0 ∧ 1 ≤ j ∧ j ≤ n.factorization p) ↔ _
  omega

theorem layers_inter {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    layers a ∩ layers b = layers (a.gcd b) := by
  ext ⟨p,j⟩
  simp only [mem_inter, mem_layers, Nat.factorization_gcd ha hb, Finsupp.inf_apply, le_inf_iff]
  tauto

theorem layers_inj : Set.InjOn layers {n | n ≠ 0} := by
  intro a ha b hb h
  apply Nat.factorization_inj ha hb
  ext p
  have le_of_eq (x y : ℕ) (he : layers x = layers y) : x.factorization p ≤ y.factorization p := by
    by_cases hx : x.factorization p = 0
    · simp [hx]
    · have hx' := (mem_layers x p (x.factorization p)).2 ⟨by omega, le_rfl⟩
      rw [he] at hx'
      exact ((mem_layers _ _ _).1 hx').2
  exact le_antisymm (le_of_eq _ _ h) (le_of_eq _ _ h.symm)

theorem card_layers (n : ℕ) : (layers n).card = Ω n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp [layers, Finset.card_sigma, Finsupp.sum, Nat.card_Icc]

theorem free_layers {r : ℕ} (hr : 2 ≤ r) {A : Finset ℕ}
    (hpos : ∀ n ∈ A, n ≠ 0) (hf : ¬ GcdBlocks.HasGcdSubset r A) :
    ¬ GcdBlocks.HasSunflower r (A.image layers) := by
  rintro ⟨g, gi, gm, K, hK⟩
  have hg (i : Fin r) : ∃ a, a ∈ A ∧ layers a = g i := Finset.mem_image.mp (gm i)
  choose a ha he using hg
  have ai : Function.Injective a := fun i j hij =>
    gi ((he i).symm.trans ((congrArg layers hij).trans (he j)))
  let u : Fin r := ⟨0, by omega⟩
  let v : Fin r := ⟨1, by omega⟩
  have huv : u ≠ v := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  have eqK (i j : Fin r) (hn : i ≠ j) : layers ((a i).gcd (a j)) = K := by
    rw [← layers_inter (hpos _ (ha i)) (hpos _ (ha j)), he, he, hK i j hn]
  refine hf ⟨a, ai, ha, (a u).gcd (a v), fun i j hij => ?_⟩
  exact layers_inj (Nat.gcd_ne_zero_left (hpos _ (ha i))) (Nat.gcd_ne_zero_left (hpos _ (ha u)))
    ((eqK i j hij).trans (eqK u v huv).symm)

private noncomputable def layerLabel : Layer ↪ ℕ where
  toFun x := Nat.nth Nat.Prime (Nat.pair x.1 x.2)
  inj' := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (Nat.nth_injective Nat.infinite_setOfPred_prime he)
    rfl

private theorem layerLabel_prime (x : Layer) : (layerLabel x).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem omega_value (E : Finset Layer) : Ω (GcdBlocks.primeValue layerLabel E) = E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [GcdBlocks.primeValue]
  | @insert x E hx ih =>
    have hx' : layerLabel x ∉ E.map layerLabel := by simpa
    have hp := (layerLabel_prime x).ne_zero
    have hz := (GcdBlocks.value_squarefree layerLabel layerLabel_prime E).ne_zero
    unfold GcdBlocks.primeValue at ih hz ⊢
    rw [Finset.map_insert, Finset.prod_insert hx', cardFactors_mul hp hz,
      cardFactors_apply_prime (layerLabel_prime x), ih, Finset.card_insert_of_notMem hx, Nat.add_comm]

def FreeAtRank (r k t : ℕ) : Prop :=
  ∃ F : Finset (Finset Layer), F.card = t ∧ (∀ E ∈ F, E.card = k) ∧ ¬ GcdBlocks.HasSunflower r F

def FreeAtOmega (r k t : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = t ∧ (∀ a ∈ A, 0 < a ∧ Ω a = k) ∧ ¬ GcdBlocks.HasGcdSubset r A

def FreeAtSquarefreeOmega (r k t : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = t ∧ (∀ a ∈ A, Squarefree a ∧ Ω a = k) ∧ ¬ GcdBlocks.HasGcdSubset r A

/-- Every counterexample at rank k can be realized using only squarefree integers. -/
theorem squarefree_of_rank {r k t : ℕ} : FreeAtRank r k t → FreeAtSquarefreeOmega r k t := by
  classical
  rintro ⟨F, hcard, hu, hf⟩
  refine ⟨F.image (GcdBlocks.primeValue layerLabel), ?_, ?_,
    GcdBlocks.free_prime_image hf layerLabel layerLabel_prime⟩
  · rw [Finset.card_image_of_injective _ (GcdBlocks.value_injective _ layerLabel_prime), hcard]
  · intro n hn
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨GcdBlocks.value_squarefree _ layerLabel_prime _, (omega_value E).trans (hu E hE)⟩

/-- With no upper bound on the integers, all three formulations have the same attainable sizes. -/
theorem omega_iff_rank {r k t : ℕ} (hr : 2 ≤ r) : FreeAtOmega r k t ↔ FreeAtRank r k t := by
  classical
  constructor
  · rintro ⟨A, hcard, hu, hf⟩
    have hp : ∀ n ∈ A, n ≠ 0 := fun n hn => (hu n hn).1.ne'
    refine ⟨A.image layers, ?_, ?_, free_layers hr hp hf⟩
    · rw [Finset.card_image_of_injOn (fun _ ha _ hb he => layers_inj (hp _ ha) (hp _ hb) he), hcard]
    · intro E he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact (card_layers a).trans (hu a ha).2
  · intro h
    obtain ⟨A, hcard, hu, hf⟩ := squarefree_of_rank h
    exact ⟨A, hcard, fun n hn => ⟨Nat.pos_of_ne_zero (hu n hn).1.ne_zero, (hu n hn).2⟩, hf⟩

theorem omega_iff_squarefree {r k t : ℕ} (hr : 2 ≤ r) :
    FreeAtOmega r k t ↔ FreeAtSquarefreeOmega r k t := by
  constructor
  · exact fun h => squarefree_of_rank ((omega_iff_rank hr).1 h)
  · rintro ⟨A, hcard, hu, hf⟩
    exact ⟨A, hcard, fun n hn => ⟨Nat.pos_of_ne_zero (hu n hn).1.ne_zero, (hu n hn).2⟩, hf⟩

/-- The exact largest size of a two-uniform sunflower-free family from Abbott–Hanson–Sauer. -/
def pairExtremum (r : ℕ) : ℕ :=
  if r % 2 = 1 then r*(r-1) else r*(2*r-3)/2

/-- The sharp semiprime threshold follows from its classical rank-two set-system version.
The lower witness can always use distinct prime factors in every member. -/
theorem semiprime_threshold_of_abbott_hanson_sauer {r : ℕ} (hr : 2 ≤ r)
    (ahs : ∀ t, FreeAtRank r 2 t ↔ t ≤ pairExtremum r) :
    (∀ A : Finset ℕ, pairExtremum r + 1 ≤ A.card → (∀ n ∈ A, 0 < n ∧ Ω n = 2) →
      GcdBlocks.HasGcdSubset r A) ∧ FreeAtSquarefreeOmega r 2 (pairExtremum r) := by
  constructor
  · intro A hsize hu
    by_contra hf
    have h := (ahs A.card).1 ((omega_iff_rank hr).1 ⟨A, rfl, hu, hf⟩)
    omega
  · exact squarefree_of_rank ((ahs _).2 (le_refl _))

/-- The only external hypothesis in the sharp 21 upper bound is the classical rank-three theorem. -/
theorem twenty_one_of_abbott_gardner (ag : ∀ t, 21 ≤ t → ¬ FreeAtRank 3 3 t)
    (A : Finset ℕ) (hsize : 21 ≤ A.card) (hA : ∀ n ∈ A, 0 < n ∧ Ω n = 3) :
    GcdBlocks.HasGcdSubset 3 A := by
  by_contra hf
  exact ag A.card hsize ((omega_iff_rank (by decide : 2 ≤ 3)).1 ⟨A, rfl, hA, hf⟩)

end SunflowerResearch
