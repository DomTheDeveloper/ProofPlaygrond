import Reverse.AffineNormalization
import Reverse.AffineVector
/-! The all-width degree classification for the original odd modular partner.
    By Dom the Developer. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ReverseRoutes.DegreeBridge
open ReverseRoutes.Degree

theorem oddPartner_degree_normalized (N : Int) (hN : N%2=1) (m : Nat) :
    vectorDegree (m+1) (m+1) (oddPartner N m)=
      max 1 (vectorDegree m m (cubePartner (targetParameter N) m)) := by
  have hf : oddPartner N m=fun w =>
      shear m (cubePartner (targetParameter N) m (shear m w).1,
        targetSign N ^^ (shear m w).2) := by
    funext w; exact oddPartner_normalized N hN m w
  rw [hf]
  exact vectorDegree_conjugated_append m m (cubePartner (targetParameter N) m) (targetSign N)

theorem oddPartner_degree_N1_N7 (N : Int) (h : N%8=1 ∨ N%8=7) (m : Nat) (hm : 1≤m) :
    vectorDegree (m+1) (m+1) (oddPartner N m)=max 1 (m-1) := by
  rw [oddPartner_degree_normalized N (by omega),
    actual_even_vectorDegree _ (target_class_even N h) m hm]
  omega

theorem oddPartner_degree_N5_N11 (N : Int) (h : N%16=5 ∨ N%16=11) (m : Nat) (hm : 1≤m) :
    vectorDegree (m+1) (m+1) (oddPartner N m)=max 1 (m-2) := by
  rw [oddPartner_degree_normalized N (by omega),
    actual_one_mod_four_vectorDegree _ (target_class_one N h) m hm]
  omega

theorem oddPartner_degree_N3_N13 (N : Int) (h : N%16=3 ∨ N%16=13) (m : Nat) (hm : 1≤m) :
    vectorDegree (m+1) (m+1) (oddPartner N m)=max 1 (m-3) := by
  rw [oddPartner_degree_normalized N (by omega),
    actual_three_mod_four_vectorDegree _ (target_class_three N h) m hm]
  omega

/-- Closed form, in the original multiplication width k. -/
def oddDegreeFormula (N : Int) (k : Nat) : Nat :=
  if N%8=1 ∨ N%8=7 then max 1 (k-3)
  else if N%16=5 ∨ N%16=11 then max 1 (k-4)
  else max 1 (k-5)

/-- The original N times odd inverse map, with its actual ANF, at every width k≥3. -/
theorem oddPartner_degree_all_width (N : Int) (k : Nat) (hN : N%2=1) (hk : 3≤k) :
    vectorDegree (k-2+1) (k-2+1) (oddPartner N (k-2))=oddDegreeFormula N k := by
  unfold oddDegreeFormula
  by_cases h1 : N%8=1 ∨ N%8=7
  · rw [ite_eq_left h1,oddPartner_degree_N1_N7 N h1 (k-2) (by omega)]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : N%16=5 ∨ N%16=11
    · rw [ite_eq_left h2,oddPartner_degree_N5_N11 N h2 (k-2) (by omega)]
      omega
    · have h3 : N%16=3 ∨ N%16=13 := by omega
      rw [ite_eq_right h2,oddPartner_degree_N3_N13 N h3 (k-2) (by omega)]
      omega

/-- An application of the universal theorem, with no large truth-table evaluation. -/
theorem oddPartner_degree_8192 (N : Int) (hN : N%2=1) :
    vectorDegree 8191 8191 (oddPartner N 8190)=
      (if N%8=1 ∨ N%8=7 then 8189 else if N%16=5 ∨ N%16=11 then 8188 else 8187) := by
  have h:=oddPartner_degree_all_width N 8192 hN (by decide)
  simpa [oddDegreeFormula] using h

#print axioms oddPartner_degree_normalized
#print axioms oddPartner_degree_N1_N7
#print axioms oddPartner_degree_N5_N11
#print axioms oddPartner_degree_N3_N13
#print axioms oddPartner_degree_all_width
#print axioms oddPartner_degree_8192
end ReverseRoutes.DegreeBridge
