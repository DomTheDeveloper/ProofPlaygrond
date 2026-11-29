module

public import GcdBlocks
public import Mathlib.Data.Nat.GCD.Basic

/-! Divisor complementation exchanges equal-GCD and equal-LCM tuples.
The set-based LCM predicate is the one in Google DeepMind's
`FormalConjectures/ErdosProblems/856.lean` (Apache 2.0). -/

@[expose] public section
namespace Erdos856

def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

end Erdos856

namespace SunflowerResearch

def divisorComplements (M : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (M / ·)

theorem divisorComplements_card {M : ℕ} (hM : M ≠ 0) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∣ M) : (divisorComplements M A).card = A.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  simpa only [Nat.div_div_self (hA x hx) hM, Nat.div_div_self (hA y hy) hM]
    using congrArg (M / ·) he

theorem divisorComplements_involution {M : ℕ} (hM : M ≠ 0) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∣ M) : divisorComplements M (divisorComplements M A) = A := by
  ext x
  constructor
  · rintro hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rwa [Nat.div_div_self (hA a ha) hM]
  · intro hx
    apply Finset.mem_image.mpr
    exact ⟨M/x, Finset.mem_image_of_mem _ hx, Nat.div_div_self (hA x hx) hM⟩

private theorem image_indexed {r : ℕ} {A : Finset ℕ} (f : Fin r → ℕ)
    (hi : Function.Injective f) (hm : ∀ i, f i ∈ A) :
    (Finset.univ.image f) ⊆ A ∧ (Finset.univ.image f).card = r := by
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hm i
  · simp [Finset.card_image_of_injective _ hi]

/-- This works for every tuple size, including zero and one. -/
theorem gcd_iff_complement_lcm {M : ℕ} (hM : M ≠ 0) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ∣ M) (r : ℕ) :
    GcdBlocks.HasGcdSubset r A ↔ Erdos856.HasEqualLcmTuple r (divisorComplements M A) := by
  constructor
  · rintro ⟨a, hi, hm, d, h⟩
    let b (i : Fin r) := M / a i
    have bi : Function.Injective b := by
      intro i j he
      apply hi
      simpa only [b, Nat.div_div_self (hA _ (hm i)) hM, Nat.div_div_self (hA _ (hm j)) hM]
        using congrArg (M / ·) he
    obtain ⟨hsub, hcard⟩ := image_indexed b bi (fun i => Finset.mem_image_of_mem (M / ·) (hm i))
    refine ⟨Finset.univ.image b, hsub, hcard, M/d, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Nat.div_lcm_eq_div_gcd (hA _ (hm i)) (hA _ (hm j))).trans
      (congrArg (M / ·) (h i j (fun hij => hxy (congrArg b hij))))
  · rintro ⟨S, hS, hcard, L, hL⟩
    let e : Fin r ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    have hdiv (x : ↥S) : M / x.val ∈ A ∧ x.val ∣ M := by
      obtain ⟨a, ha, hv⟩ := Finset.mem_image.mp (hS x.property)
      rw [← hv, Nat.div_div_self (hA _ ha) hM]
      exact ⟨ha, Nat.div_dvd_of_dvd (hA _ ha)⟩
    let a (i : Fin r) := M / (e i).val
    have ai : Function.Injective a := by
      intro i j he
      apply e.injective
      apply Subtype.ext
      simpa only [a, Nat.div_div_self (hdiv (e i)).2 hM, Nat.div_div_self (hdiv (e j)).2 hM]
        using congrArg (M / ·) he
    refine ⟨a, ai, fun i => (hdiv (e i)).1, M/L, ?_⟩
    intro i j hij
    have hdistinct : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he))
    have hcomp := Nat.div_lcm_eq_div_gcd (hA _ (hdiv (e i)).1) (hA _ (hdiv (e j)).1)
    simp only [Nat.div_div_self (hdiv (e i)).2 hM, Nat.div_div_self (hdiv (e j)).2 hM] at hcomp
    have hg : (a i).gcd (a j) ∣ M := (Nat.gcd_dvd_left _ _).trans (hA _ (hdiv (e i)).1)
    rw [← Nat.div_div_self hg hM]
    congr 1
    exact hcomp.symm.trans (hL _ (e i).property _ (e j).property hdistinct)

end SunflowerResearch
