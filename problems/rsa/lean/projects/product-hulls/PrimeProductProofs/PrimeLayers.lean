import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Encodable.Basic

/-! Arithmetic encoding for the second reduction of Erdős problem 535. -/

namespace PrimeProductProofs.PrimeLayers

private abbrev Label := (Σ _ : ℕ, ℕ) ⊕ ℕ

private def labelMap : Label ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩

/-- Prime powers are represented by their prime and a zero-based exponent level. -/
private def layers (t n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (n.primeFactors.filter (t < ·)).sigma (fun p => Finset.range (n.factorization p))

private def encode (t K n : ℕ) : Finset ℕ :=
  ((layers t n).disjSum (Finset.range (K - (layers t n).card))).map labelMap

private lemma card_layers (t n : ℕ) :
    (layers t n).card = ∑ p ∈ n.primeFactors.filter (t < ·), n.factorization p := by
  simp [layers, Finset.card_sigma]

private lemma marker_mem {t K n p j : ℕ} (hp : t < p) :
    labelMap (.inl ⟨p, j⟩) ∈ encode t K n ↔ j < n.factorization p := by
  rw [encode, Finset.mem_map', Finset.inl_mem_disjSum, layers, Finset.mem_sigma]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hs : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    exact ⟨⟨(Nat.support_factorization n) ▸ hs, hp⟩, h⟩

private lemma exp_le_log₂ {n N : ℕ} (hn : n ∈ Finset.Icc 1 N) (p : ℕ) :
    n.factorization p ≤ Nat.log 2 N := by
  by_cases hp : p.Prime
  · apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left hp.two_le _).trans
      ((Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.ordProj_dvd n p)).trans
        (Finset.mem_Icc.mp hn).2)
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

/-- This is the complete type of H2 in the public R2 reduction. The full
small-prime exponent vector is recorded in a finite color. -/
theorem erdos535_R2_H2 :
  ∀ t K N : ℕ,
    (∀ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors.filter (t < ·), n.factorization p ≤ K) →
    ∃ (g : ℕ → Fin (t + 1) → Fin (Nat.log 2 N + 1)) (enc : ℕ → Finset ℕ),
      (∀ n ∈ Finset.Icc 1 N, (enc n).card = K) ∧
      ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N, ∀ c ∈ Finset.Icc 1 N, ∀ d ∈ Finset.Icc 1 N,
        g a = g b → g a = g c → g a = g d →
        enc a ∩ enc b = enc c ∩ enc d → Nat.gcd a b = Nat.gcd c d := by
  intro t K N hK
  let g (n : ℕ) (p : Fin (t+1)) : Fin (Nat.log 2 N+1) :=
    ⟨min (n.factorization p) (Nat.log 2 N), Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨g, encode t K, ?_, ?_⟩
  · intro n hn
    have hk : (layers t n).card ≤ K := (card_layers t n) ▸ hK n hn
    simp [encode, Nat.add_sub_of_le hk]
  · intro a ha b hb c hc d hd hab hac had hinter
    have n0 {n : ℕ} (hn : n ∈ Finset.Icc 1 N) : n ≠ 0 :=
      Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (n0 ha)) (Nat.gcd_ne_zero_left (n0 hc))
    intro p
    rw [Nat.factorization_gcd (n0 ha) (n0 hb), Nat.factorization_gcd (n0 hc) (n0 hd),
      Finsupp.inf_apply, Finsupp.inf_apply]
    change min (a.factorization p) (b.factorization p) = min (c.factorization p) (d.factorization p)
    by_cases hp : t < p
    · have hlevel (j : ℕ) : j < min (a.factorization p) (b.factorization p) ↔
            j < min (c.factorization p) (d.factorization p) := by
        have h := Finset.ext_iff.mp hinter (labelMap (.inl ⟨p, j⟩))
        simpa only [Finset.mem_inter, marker_mem hp, lt_min_iff] using h
      apply le_antisymm
      · by_contra! h
        exact (lt_irrefl _) ((hlevel _).mp h)
      · by_contra! h
        exact (lt_irrefl _) ((hlevel _).mpr h)
    · let i : Fin (t+1) := ⟨p, by omega⟩
      have feq {x y : ℕ} (hx : x ∈ Finset.Icc 1 N) (hy : y ∈ Finset.Icc 1 N)
          (he : g x = g y) : x.factorization p = y.factorization p := by
        have h := congrArg Fin.val (congrFun he i)
        simpa only [g, i, min_eq_left (exp_le_log₂ hx p), min_eq_left (exp_le_log₂ hy p)] using h
      rw [← feq ha hb hab, ← feq ha hc hac, ← feq ha hd had]

end PrimeProductProofs.PrimeLayers
