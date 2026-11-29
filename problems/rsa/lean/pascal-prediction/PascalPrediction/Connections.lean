import PascalPrediction.Interpolation
import PascalPrediction.Paper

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

#print axioms multiplicityVanishing_proof
#print axioms seedRootBound_proof
#print axioms weightSubstitution_proof
end PascalPrediction.Paper
