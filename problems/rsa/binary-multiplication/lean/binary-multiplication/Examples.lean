import BinaryMultiplication

/-! Executable examples accompanying the universally quantified proofs. -/
open BinaryMultiplication

private def matrix (m r code : ℕ) : Instance :=
  ⟨m,r,List.ofFn (fun pos : Fin (m*r) => code.testBit pos.val),by simp⟩

/-- Compare an independently evaluated row sum with the bit-level tableau verifier. -/
private def compare (I : Instance) (mask : ℕ) : Bool × Bool :=
  let x : Selection I.cols := fun j => mask.testBit j.val
  let source := (List.range I.rows).all (fun i => decide (rowCount I x i = 1))
  let P := printPuzzle I
  let a := encoded I.rows x
  let w := List.ofFn (fun i : Fin P.factor.length => a.testBit i.val)
  (source,(verify P w).1)

private def twoByTwo : List (Bool × Bool) :=
  (List.range 16).flatMap (fun t => (List.range 4).map (compare (matrix 2 2 t)))

#eval (twoByTwo.length, (twoByTwo.filter (fun p => p.1 != p.2)).length)
#eval (List.range 4).map (compare (matrix 2 2 13))
#eval (compare (matrix 0 0 0) 0, compare (matrix 1 0 0) 0)
