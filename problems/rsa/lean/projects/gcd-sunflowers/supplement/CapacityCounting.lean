import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The small-prime code and fiber argument are adapted from Kenta Kitamura,
`Erdos535/Encoding.lean` and `Counting.lean` at 962e156cca56704950f55323579858a332c142f2
(Apache-2.0). Here the rank-dependent bound need not be an integer power. -/
open Finset
open ArithmeticFunction
open scoped Omega

namespace SunflowerCapacity

abbrev Layer := Σ _ : ℕ, ℕ

/-- Each prime contributes one element for each positive exponent up to its valuation. -/
def layers (n : ℕ) : Finset Layer :=
  n.factorization.support.sigma fun p => Icc 1 (n.factorization p)

@[simp] theorem mem_layers (n p j : ℕ) :
    (⟨p, j⟩ : Layer) ∈ layers n ↔ 1 ≤ j ∧ j ≤ n.factorization p := by
  rw [layers, mem_sigma, mem_Icc, Finsupp.mem_support_iff]
  change (n.factorization p ≠ 0 ∧ 1 ≤ j ∧ j ≤ n.factorization p) ↔
    1 ≤ j ∧ j ≤ n.factorization p
  omega

theorem layers_inter {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    layers a ∩ layers b = layers (a.gcd b) := by
  apply Finset.ext
  rintro ⟨p, j⟩
  simp only [mem_inter, mem_layers, Nat.factorization_gcd ha hb, Finsupp.inf_apply, le_inf_iff]
  tauto

theorem layers_injOn : Set.InjOn layers {n | n ≠ 0} := by
  intro a ha b hb h
  apply Nat.factorization_inj ha hb
  ext p
  have le_of_layers_eq (x y : ℕ) (heq : layers x = layers y) :
      x.factorization p ≤ y.factorization p := by
    by_cases hx : x.factorization p = 0
    · simp [hx]
    · have hm := (mem_layers x p (x.factorization p)).2 ⟨by omega, le_rfl⟩
      rw [heq] at hm
      exact ((mem_layers _ _ _).1 hm).2
  exact le_antisymm (le_of_layers_eq a b h) (le_of_layers_eq b a h.symm)

@[simp] theorem card_layers (n : ℕ) : (layers n).card = Ω n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp [layers, Finset.card_sigma, Finsupp.sum, Nat.card_Icc]


def Free (r : ℕ) (F : Finset (Finset Layer)) : Prop :=
  ¬ ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset Layer,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

def Attainable (r k q : ℕ) : Prop :=
  ∃ F : Finset (Finset Layer), F.card = q ∧ (∀ E ∈ F, E.card = k) ∧ Free r F

noncomputable def H (r k : ℕ) := sSup {q : ℕ | Attainable r k q}
def rates (r : ℕ) : Set ℝ :=
  {x | ∃ k q : ℕ, 0 < k ∧ 0 < q ∧ Attainable r k q ∧ x = Real.log q / k}
noncomputable def sigma (r : ℕ) := sSup (rates r)

def intervalSizes (r N : ℕ) (sf : Bool) : Set ℕ :=
  {k | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    (∀ S ⊆ A, S.card = r → ¬ ∃ d, (S : Set ℕ).Pairwise fun a b => a.gcd b = d) ∧
    (sf = true → ∀ n ∈ A, Squarefree n) ∧ A.card = k}

noncomputable def extremum (r N : ℕ) (sf : Bool) := sSup (intervalSizes r N sf)
def CapBound (r : ℕ) (cap : ℕ → ℕ) :=
  ∀ k (F : Finset (Finset Layer)), (∀ A ∈ F, A.card = k) → cap k < F.card →
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset Layer, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- Bound a finite set by the number of bins times the largest fiber. -/
theorem card_le_mul_of_fibers {α β : Type*} [DecidableEq β] {A : Finset α}
    (g : α → β) (B : Finset β) (M : ℕ) (hmap : ∀ a ∈ A, g a ∈ B)
    (hbound : ∀ b ∈ B, (A.filter fun a => g a = b).card ≤ M) :
    A.card ≤ B.card * M := by
  calc
    A.card = ∑ b ∈ B, (A.filter fun a => g a = b).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _b ∈ B, M := Finset.sum_le_sum hbound
    _ = B.card * M := by simp

/-- Pull back the sunflower selected from an injective image. -/
theorem sunflower_in_image {r k : ℕ} {cap : ℕ → ℕ}
    (bound : CapBound r cap) (A : Finset ℕ) (encode : ℕ → Finset Layer)
    (hinj : Set.InjOn encode A) (hsize : ∀ a ∈ A, (encode a).card = k)
    (h : cap k < A.card) :
    ∃ S ⊆ A, S.card = r ∧ ∃ K : Finset Layer,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → encode a ∩ encode b = K := by
  have imageCard := Finset.card_image_of_injOn hinj
  obtain ⟨G, hG, hcard, K, hK⟩ :=
    bound k (A.image encode)
      (by simpa only [Finset.forall_mem_image] using hsize) (by rwa [imageCard])
  let S := A.filter fun a => encode a ∈ G
  have hs : S ⊆ A := filter_subset _ _
  have himage : S.image encode = G := by
    apply Finset.Subset.antisymm
    · simp [S, image_subset_iff]
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (hG hy)
      exact mem_image_of_mem encode (mem_filter.mpr ⟨ha, hy⟩)
  refine ⟨S, hs, ?_, K, ?_⟩
  · rw [← hcard, ← himage, card_image_of_injOn (hinj.mono hs)]
  · intro a ha b hb hab
    exact hK _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
      (fun heq => hab (hinj (hs ha) (hs hb) heq))


private def largeLayers (T n : ℕ) : Finset Layer :=
  (n.factorization.support.filter (T < ·)).sigma fun p => Icc 1 (n.factorization p)

private theorem mem_largeLayers (T n p j : ℕ) :
    (⟨p, j⟩ : Layer) ∈ largeLayers T n ↔
      T < p ∧ 1 ≤ j ∧ j ≤ n.factorization p := by
  rw [largeLayers, mem_sigma, mem_filter, mem_Icc, Finsupp.mem_support_iff]
  change ((n.factorization p ≠ 0 ∧ T < p) ∧ (1 ≤ j ∧ j ≤ n.factorization p)) ↔ _
  omega

theorem pow_card_largeLayers_le {T n : ℕ} (hn : n ≠ 0) :
    (T + 1) ^ (largeLayers T n).card ≤ n := by
  calc
    _ = (T + 1) ^ ∑ p ∈ n.factorization.support.filter (T < ·), n.factorization p := by
      simp [largeLayers, Finset.card_sigma, Nat.card_Icc]
    _ = ∏ p ∈ n.factorization.support.filter (T < ·), (T + 1) ^ n.factorization p := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ n.factorization.support.filter (T < ·), p ^ n.factorization p :=
      Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (by
        exact Nat.succ_le_of_lt (mem_filter.mp hp).2) _
    _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
      apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _)
      intro p hp _
      have hp' : p ∈ n.primeFactors := (Nat.support_factorization n) ▸ hp
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp').pos
    _ = n := Nat.prod_factorization_pow_eq_self hn

theorem two_pow_factorization_le {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    2 ^ n.factorization p ≤ n := by
  by_cases hp : p ∈ n.factorization.support
  · have hp' : p ∈ n.primeFactors := (Nat.support_factorization n) ▸ hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    exact (Nat.pow_le_pow_left hprime.two_le _).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        ((hprime.pow_dvd_iff_le_factorization hn).mpr le_rfl))
  · have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simpa [hzero] using Nat.one_le_iff_ne_zero.mpr hn

private def smallCode (T E n : ℕ) (p : Fin (T + 1)) : Fin (E + 1) :=
  ⟨min (n.factorization p) E, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem factorization_eq_of_smallCode_eq {T E a b p : ℕ} (hp : p ≤ T)
    (ha : a.factorization p ≤ E) (hb : b.factorization p ≤ E)
    (h : smallCode T E a = smallCode T E b) :
    a.factorization p = b.factorization p := by
  have := congrArg (fun code : Fin (T + 1) → Fin (E + 1) =>
    (code ⟨p, Nat.lt_succ_of_le hp⟩).val) h
  simpa [smallCode, min_eq_left ha, min_eq_left hb] using this

private theorem layers_eq_of_codes_eq {T a b : ℕ}
    (hsmall : ∀ p ≤ T, a.factorization p = b.factorization p)
    (hlarge : largeLayers T a = largeLayers T b) :
    layers a = layers b := by
  apply Finset.ext
  rintro ⟨p, j⟩
  by_cases hp : p ≤ T
  · simp only [mem_layers, hsmall p hp]
  · have hh := congrArg (fun S : Finset Layer => (⟨p, j⟩ : Layer) ∈ S) hlarge
    simpa only [mem_largeLayers, Nat.lt_of_not_ge hp, true_and, mem_layers, eq_iff_iff] using hh

private theorem gcd_eq_of_large_inter_eq {T a b c d : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hsmall₁ : ∀ p ≤ T, a.factorization p = c.factorization p)
    (hsmall₂ : ∀ p ≤ T, b.factorization p = d.factorization p)
    (hlarge : largeLayers T a ∩ largeLayers T b = largeLayers T c ∩ largeLayers T d) :
    a.gcd b = c.gcd d := by
  apply layers_injOn (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hc)
  rw [← layers_inter ha hb, ← layers_inter hc hd]
  apply Finset.ext
  rintro ⟨p, j⟩
  by_cases hp : p ≤ T
  · simp only [mem_inter, mem_layers, hsmall₁ p hp, hsmall₂ p hp]
  · have hh := congrArg (fun S : Finset Layer => (⟨p, j⟩ : Layer) ∈ S) hlarge
    simpa only [mem_inter, mem_largeLayers, Nat.lt_of_not_ge hp, true_and, mem_layers,
      eq_iff_iff] using hh

/-- Count the possible small-prime codes and large-layer sizes, then use the uniform bound
on each fiber. -/
theorem card_le_of_layers_bounds {r T E K : ℕ} {cap : ℕ → ℕ} (hr : 3 ≤ r) (hC : Monotone cap)
    (bound : CapBound r cap) (A : Finset ℕ)
    (hpos : ∀ a ∈ A, a ≠ 0)
    (hexp : ∀ a ∈ A, ∀ p, a.factorization p ≤ E)
    (hlarge : ∀ a ∈ A, (largeLayers T a).card ≤ K)
    (hfree : ∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => a.gcd b = d)) :
    A.card ≤ ((E + 1) ^ (T + 1) * (K + 1)) * cap K := by
  let bin (n : ℕ) := (smallCode T E n, (largeLayers T n).card)
  let bins : Finset ((Fin (T + 1) → Fin (E + 1)) × ℕ) :=
    univ ×ˢ range (K + 1)
  have hbcard : bins.card = (E + 1) ^ (T + 1) * (K + 1) := by
    simp [bins]
  rw [← hbcard]
  apply card_le_mul_of_fibers bin bins (cap K)
  · intro a ha
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (hlarge a ha))⟩
  · rintro ⟨code, j⟩ hj
    let fiber := A.filter fun a => bin a = (code, j)
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hj).2)
    have haA : ∀ a ∈ fiber, a ∈ A := fun _ h => (mem_filter.mp h).1
    have hbin : ∀ a ∈ fiber, bin a = (code, j) := fun _ h => (mem_filter.mp h).2
    have hsmall : ∀ a ∈ fiber, ∀ b ∈ fiber, ∀ p ≤ T,
        a.factorization p = b.factorization p := by
      intro a ha b hb p hp
      exact factorization_eq_of_smallCode_eq hp (hexp a (haA a ha) p) (hexp b (haA b hb) p)
        (congrArg Prod.fst ((hbin a ha).trans (hbin b hb).symm))
    have hinj : Set.InjOn (largeLayers T) fiber := by
      intro a ha b hb heq
      exact layers_injOn (hpos a (haA a ha)) (hpos b (haA b hb))
        (layers_eq_of_codes_eq (hsmall a ha b hb) heq)
    have hc : fiber.card ≤ cap j := by
      by_contra! hcard
      obtain ⟨S, hS, hScard, core, hcore⟩ :=
        sunflower_in_image bound fiber (largeLayers T) hinj
          (fun a ha => congrArg Prod.snd (hbin a ha)) hcard
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      have nz : ∀ a ∈ S, a ≠ 0 := fun a ha => hpos a (haA a (hS ha))
      apply hfree S (hS.trans (filter_subset _ _)) hScard
      refine ⟨a.gcd b, ?_⟩
      intro x hx y hy hxy
      exact gcd_eq_of_large_inter_eq (nz x hx) (nz y hy) (nz a ha) (nz b hb)
        (hsmall x (hS hx) a (hS ha)) (hsmall y (hS hy) b (hS hb))
        ((hcore x hx y hy hxy).trans (hcore a ha b hb hab).symm)
    exact hc.trans (hC hjK)

theorem f_le_of_power_bounds {r N T E K : ℕ} {cap : ℕ → ℕ} (hr : 3 ≤ r) (hC : Monotone cap)
    (bound : CapBound r cap) (hE : ∀ j, 2 ^ j ≤ N → j ≤ E)
    (hK : ∀ j, (T + 1) ^ j ≤ N → j ≤ K) :
    extremum r N false ≤ ((E + 1) ^ (T + 1) * (K + 1)) * cap K := by
  unfold extremum intervalSizes
  apply csSup_le
  · refine ⟨0, ∅, empty_subset _, ?_, by simp, rfl⟩
    intro S hS hc
    have hcard := Finset.card_le_card hS
    simp only [card_empty] at hcard
    omega
  · rintro k ⟨A, hA, hfree, _, rfl⟩
    have hn : ∀ a ∈ A, a ≠ 0 := fun a ha => Nat.ne_of_gt ((mem_Icc.mp (hA ha)).1)
    exact card_le_of_layers_bounds hr hC bound A hn
      (fun a ha p => hE _ ((two_pow_factorization_le (hn a ha) p).trans (mem_Icc.mp (hA ha)).2))
      (fun a ha => hK _ ((pow_card_largeLayers_le (hn a ha)).trans (mem_Icc.mp (hA ha)).2))
      hfree

end SunflowerCapacity

