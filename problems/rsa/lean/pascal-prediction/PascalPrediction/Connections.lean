import PascalPrediction.Interpolation
import PascalPrediction.Paper
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace PascalPrediction.Paper
open Polynomial

theorem multiplicityVanishing_proof : multiplicityVanishing := by
  intro F inst Z P w D hpow hweight hdegree
  exact Interpolation.multiplicity_cutoff Z P w hpow hweight hdegree

theorem seedRootBound_proof {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    SeedRootBound (F:=F) k := by
  classical
  intro T hT exponents
  exact Interpolation.seed_root_count k T hT exponents

theorem weightSubstitution_proof : weightSubstitution := by
  intro F inst G P d D hP hw hne
  have hG : G ≠ 0 := by
    intro hz
    apply hne
    simp [substY,hz]
  let j := G.natDegree
  have hj : j ∈ G.support := Polynomial.natDegree_mem_support_of_nonzero hG
  have hcoeff := Polynomial.mem_support_iff.mp hj
  have hi := Polynomial.natDegree_mem_support_of_nonzero hcoeff
  have h := hw j hj _ hi
  have hD : 0 < D := by omega
  exact Interpolation.weighted_substitution G P hD hP hw

/-- Convert the congruence to the integer witness used in the one-bit paper. -/
theorem square_neg_one_iff_integer (n : ℕ) :
    IsSquare (-1 : ZMod n) ↔ ∃ u : ℤ, (n:ℤ) ∣ u^2+1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective x
    refine ⟨u, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    rw [hu, pow_two, ← hx]
    simp
  · rintro ⟨u,hu⟩
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
    push_cast at hh
    exact ⟨(u:ZMod n), by linear_combination -hh⟩

theorem two_squares_squarefree (n : ℕ) (hn : Squarefree n) :
    IsSquare (-1 : ZMod n) ↔ ∃ a b : ℕ, a^2+b^2=n := by
  constructor
  · intro h
    obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
    exact ⟨a,b,hab.symm⟩
  · rintro ⟨x,y,hxy⟩
    obtain ⟨a,b,hab,hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp ⟨x,y,hxy.symm⟩
    have unit : IsUnit a := hn a ⟨b, by simpa [pow_two] using hab⟩
    have one : a=1 := Nat.isUnit_iff.mp unit
    have eq : n=b := by simpa [one] using hab
    rw [eq]
    exact hb

theorem naturalBitEquivalences_proof : NaturalBitEquivalences := by
  intro q p hq hp _h2 ord _balance hn
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (ne_of_gt ord)
  have hf : Squarefree (p*q) := (Nat.squarefree_mul hc).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩
  have residues : (p%4=1 ∧ q%4=1) ∨ (p%4=3 ∧ q%4=3) := by
    rw [Nat.mul_mod] at hn
    have hp' := Nat.mod_lt p (by decide : 0<4)
    have hq' := Nat.mod_lt q (by decide : 0<4)
    interval_cases a : p%4 <;> interval_cases b : q%4 <;> simp_all
  have first : countWord p q 1=1 ↔ q%4=1 := by
    unfold countWord
    rcases residues with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
  have criterion : IsSquare (-1 : ZMod (p*q)) ↔ q%4=1 := by
    constructor
    · intro h
      have d : q ∣ p*q := ⟨p,mul_comm _ _⟩
      have hh := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd d h)
      omega
    · intro h
      apply ZMod.isSquare_neg_one_mul hc
      · apply ZMod.exists_sq_eq_neg_one_iff.mpr
        omega
      · apply ZMod.exists_sq_eq_neg_one_iff.mpr
        omega
  exact ⟨first, first.trans (criterion.symm.trans (square_neg_one_iff_integer _)),
    first.trans (criterion.symm.trans (two_squares_squarefree _ hf))⟩

#print axioms naturalBitEquivalences_proof
#print axioms multiplicityVanishing_proof
#print axioms seedRootBound_proof
#print axioms weightSubstitution_proof
end PascalPrediction.Paper
