import Mathlib
import PascalPrediction.Challenge

namespace PascalPrediction.Wide
open PascalPrediction.Challenge

def start := root+1
def width : ℕ := 2^40
def firstUntested := start+width+1
def gap : ℕ := 19293058682868470734614653077858018418994373093373207536606129220510274475482
def baseModuli : List ℕ := [19,17,13,11,7,5,27,64]
def remainingModuli : List ℕ := [23,29,31,37,41,43,47,53,59,61,67,71,73,
  79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163]
def wheelPeriod : ℕ := 2793510720

theorem finite_parameters :
    width=1099511627776 ∧ baseModuli.prod=wheelPeriod ∧
    width/wheelPeriod=393 ∧ width%wheelPeriod=1661914816 ∧ 2^253 ≤ gap ∧ gap < 2^254 ∧
    (gap/2-1)^2+N < firstUntested^2 ∧ firstUntested^2 ≤ (gap/2)^2+N ∧
    gap=2*(gap/2) ∧ start%2=0 ∧ width%2=0 := by decide +kernel

/-- Direct mathematical meaning of the two CRT computations. An offset is ruled
out by at least one modulus. The independent witnesses are computational evidence
for this finite proposition. All subsequent implications are unconditional logic. -/
def ResidueCover : Prop :=
  ∀ i : Fin width, ∃ m ∈ baseModuli ++ remainingModuli, 0<m ∧
    ∀ h : Fin m, (start+(i:ℕ))^2 % m ≠ (N+(h:ℕ)^2)%m

theorem no_square_of_cover (cover : ResidueCover) {i h : ℕ} (hi : i<width) :
    (start+i)^2 ≠ N+h^2 := by
  intro equality
  obtain ⟨m,_,hm,exclude⟩ := cover ⟨i,hi⟩
  let u : Fin m := ⟨h%m,Nat.mod_lt h hm⟩
  have congruence : N+(u:ℕ)^2 ≡ N+h^2 [MOD m] :=
    (Nat.ModEq.refl N).add ((Nat.mod_modEq h m).pow 2)
  apply exclude u
  change (start+i)^2%m=(N+(u:ℕ)^2)%m
  rw [equality]
  exact congruence.symm

theorem gap_of_cover (cover : ResidueCover) {a h : ℕ} (ha : start ≤ a)
    (odd : a%2=1) (he : a^2=N+h^2) : gap ≤ 2*h := by
  obtain ⟨_,_,_,_,_,_,lower,_,even,hs,hw⟩ := finite_parameters
  have beyond : firstUntested ≤ a := by
    by_contra! small
    unfold firstUntested at small
    have off : a-start < width := by omega
    have recover : start+(a-start)=a := by omega
    exact no_square_of_cover cover (h:=h) off (by rw [recover]; exact he)
  have ls : firstUntested^2 ≤ a^2 := by gcongr
  by_contra! bad
  have hs' : h ≤ gap/2-1 := by omega
  have us : h^2 ≤ (gap/2-1)^2 := by gcongr
  omega

#print axioms finite_parameters
#print axioms no_square_of_cover
#print axioms gap_of_cover
end PascalPrediction.Wide
