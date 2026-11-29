module

public import Init

public section

namespace Factoring.Three.Threshold

/-- Gives 0.900 < log2(1792)/12 after taking logarithms. -/
theorem lowerContraction : (2:Nat)^54 < 1792^5 := by decide +kernel

/-- Gives log2(1792)/12 < 0.901 after taking logarithms. -/
theorem upperContraction : (1792:Nat)^250 < 2^2703 := by decide +kernel

/-- A lower bound for 6H₁₇ is already greater than one. -/
theorem seventeen : (10:Nat)^17 < 6 * 9^17 := by decide +kernel

/-- Using ρ < 901/1000, the first slope is smaller than 923/1000. -/
theorem firstUpper : 901 * (48 * (3 * 48^8)) + 1000 * (3 * 48^8) + 1000 * 48
    < 923 * (48 * (3 * 48^8)) := by decide +kernel

/-- From level one, K ≥ 100000 and G ≥ K, so the total excess is at most 2/100000. -/
theorem kOneLarge : 100000 ≤ (9:Nat)*48^16 := by decide +kernel

/-- The resulting upper bound for 6H₁₈ is smaller than one. -/
theorem eighteen : 6 * 923 * (90102:Nat)^17 < 1000 * 100000^17 := by decide +kernel

/-- Pascal's recurrence gives the sizes of successive weight layers. -/
def layers : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let row := layers n
    List.zipWith (· + ·) (0 :: row) (row ++ [0])

def batches (sizes : List Nat) (capacity : Nat) : Nat :=
  (sizes.map (fun x => (x+capacity-1)/capacity)).sum

/-- The finite example uses actual layer sizes, remaining correct after all ceilings. -/
theorem twentyBlocks :
    (layers 20).length = 21 ∧ (layers 20).max? = some 184756 ∧
    (2^20+21-1)/21 = (49933:Nat) ∧ batches (layers 20) 49933 = 36 ∧
    1369 * (49933:Nat)^2 < 100 * 184756^2 := by decide +kernel

#print axioms lowerContraction
#print axioms upperContraction
#print axioms seventeen
#print axioms eighteen
#print axioms twentyBlocks

end Factoring.Three.Threshold
