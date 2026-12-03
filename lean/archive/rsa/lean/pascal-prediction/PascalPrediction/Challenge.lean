import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Tactic.Omega

/-! Finite arithmetic certificates for the public RSA-280 integer. -/
namespace PascalPrediction.Challenge

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def N : Nat := 1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789
def root : Nat := 42316754995696390458380003904983624140069420419900676802287290539725136867026773625921440090103054407911474505172887234418796462843177291355
def menu : List Nat := (List.range 97).map (fun i ↦ root - 2*i)
def residue : Nat := 678291189443017424027147860395997865726685297886970761769261206860280908224945695898065286501460489302814041422536229305232679304231672453485033390080753819232710145995268668423596631174294194942372760825813863994716252739689650282142954531295365942496174792278813018428129397209

theorem size_certificate : 10^279 ≤ N ∧ N+1 ≤ 10^280 ∧ 2^927 ≤ N ∧ N+1 ≤ 2^928 := by
  decide +kernel

theorem sqrt_certificate : root^2 ≤ N ∧ N+1 ≤ (root+1)^2 ∧ root % 2 = 1 := by
  decide +kernel

theorem residue_classes : N % 4 = 1 ∧ N % 8 = 5 := by decide +kernel

theorem product_certificate :
    menu.foldl (fun a r ↦ (a*r)%N) 1 = residue ∧ Nat.gcd residue N = 1 := by
  decide +kernel

theorem individual_checks : menu.all (fun r ↦ decide (2 ≤ r ∧ Nat.gcd r N = 1)) = true := by
  decide +kernel

theorem excludes_every_candidate {r : Nat} (hr : r ∈ menu) : ¬ r ∣ N := by
  have H : 2 ≤ r ∧ Nat.gcd r N = 1 := by
    simpa using (List.all_eq_true.mp individual_checks r hr)
  intro hd
  have d : r ∣ Nat.gcd r N := Nat.dvd_gcd (Nat.dvd_refl r) hd
  rw [H.2] at d
  have small := Nat.le_of_dvd (by decide : Nat.succ 0 ≤ 1) d
  omega

def outerDegree (k t : Nat) := (k+t-1)/t-1
def maximumList (Q d : Nat) := 2500*(Q-d)/(Q-2500*d)

theorem quarter_grid :
    (928+3)/4-1 = 231 ∧ outerDegree 231 16 = 14 ∧ 2500*14+1 ≤ 2^16 ∧
    (2^16)^2 = 4294967296 ∧ maximumList (2^16) 14 = 5364 := by decide +kernel

theorem full_grid :
    outerDegree 463 17 = 27 ∧ outerDegree 464 17 = 27 ∧ (2^17)^2 = 17179869184 ∧
    2500*27+1 ≤ 2^17 ∧ maximumList (2^17) 27 = 5153 := by decide +kernel

/-- The unperturbed 97-word row-mixing model has strictly less than 51 percent agreement. -/
theorem ninetySeven_below_threshold (hits : Nat)
    (bound : 2*hits ≤ 131072*(131072+97*27)) :
    100*hits+1 ≤ 51*131072^2 := by
  change 2*hits ≤ 17523146752 at bound
  change 100*hits+1 ≤ 876173328384
  omega

theorem two_model_bound (hits : Nat)
    (bound : 2*hits ≤ 131072*(131072+2*27)) :
    10000*hits+1 ≤ 5003*131072^2 := by
  change 2*hits ≤ 17186947072 at bound
  change 10000*hits+1 ≤ 85950885527552
  omega

theorem sparse_budget :
    outerDegree 463 9 = 51 ∧ 3*51+2 = 155 ∧ 16*155 = 2480 := by decide

#print axioms excludes_every_candidate
#print axioms product_certificate
#print axioms ninetySeven_below_threshold
end PascalPrediction.Challenge
