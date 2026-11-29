module
public import Lean
public section
namespace PascalBit

/-- Binary tables, recursive finite differences, and Hamming distance. -/
inductive Table : Nat → Type where
  | bit : Bool → Table 0
  | pair {n : Nat} : Table n → Table n → Table (n+1)

namespace Table

def weight : {n : Nat} → Table n → Nat
  | _, .bit b => if b then 1 else 0
  | _, .pair a b => weight a + weight b

def difference : {n : Nat} → Table n → Table n → Table n
  | _, .bit a, .bit b => .bit (a ^^ b)
  | _, .pair a b, .pair c d => .pair (difference a c) (difference b d)

def degreeAtMost : {n : Nat} → Nat → Table n → Prop
  | _, _, .bit _ => True
  | _, 0, .pair a b => a=b ∧ degreeAtMost 0 a
  | _, d+1, .pair a b => degreeAtMost (d+1) a ∧ degreeAtMost d (difference a b)

theorem differenceWeight {n : Nat} (a b : Table n) :
    weight (difference a b) ≤ weight a + weight b := by
  induction a with
  | bit u => cases b with | bit v => cases u <;> cases v <;> decide
  | pair l r il ir =>
    cases b with
    | pair s t =>
      have h₁ := il s
      have h₂ := ir t
      simp only [difference,weight]
      omega

theorem eqOfZeroDifference {n : Nat} (a b : Table n) (h : weight (difference a b)=0) : a=b := by
  induction a with
  | bit u => cases b with | bit v => cases u <;> cases v <;> simp_all [difference,weight]
  | pair l r il ir =>
    cases b with
    | pair s t =>
      simp only [difference,weight] at h
      have e := il s (by omega)
      have f := ir t (by omega)
      rw [e,f]

/-- A nonzero multilinear binary function of degree at most d has this minimum weight. -/
theorem reedMullerDistance {n : Nat} (a : Table n) (d : Nat)
    (deg : degreeAtMost d a) (nz : 0 < weight a) : 2^(n-d) ≤ weight a := by
  induction n generalizing d with
  | zero =>
    cases a with
    | bit z => simp only [Nat.zero_sub,Nat.pow_zero]; omega
  | succ n ih =>
    cases a with
    | pair l r =>
      simp only [weight] at nz ⊢
      cases d with
      | zero =>
        obtain ⟨eq,lo⟩ := deg
        subst r
        have bound := ih l 0 lo (by omega)
        simp only [Nat.sub_zero,Nat.pow_succ] at bound ⊢
        omega
      | succ d =>
        obtain ⟨lo,deriv⟩ := deg
        simp only [Nat.succ_sub_succ_eq_sub]
        by_cases h : weight (difference l r)=0
        · have eq := eqOfZeroDifference l r h
          subst r
          have base := ih l (d+1) lo (by omega)
          by_cases hdn : d<n
          · have step : n-d = n-(d+1)+1 := by omega
            rw [step,Nat.pow_succ]
            omega
          · have step : n-d=0 := by omega
            rw [step,Nat.pow_zero]
            omega
        · have base := ih (difference l r) d deriv (by omega)
          exact Nat.le_trans base (differenceWeight l r)

theorem quadraticFour {a : Table 4} (deg : degreeAtMost 2 a) (nz : 0<weight a) :
    4≤weight a := reedMullerDistance a 2 deg nz

#print axioms differenceWeight
#print axioms eqOfZeroDifference
#print axioms reedMullerDistance
#print axioms quadraticFour
end Table
end PascalBit
