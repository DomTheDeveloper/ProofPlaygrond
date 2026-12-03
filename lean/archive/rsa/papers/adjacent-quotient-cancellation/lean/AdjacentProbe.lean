import AdjacentCancellation

/- Fixed tiny executable fixture. By Dom the Developer. -/

open CertifiedCollision.QuotientBlocks
open CertifiedCollision.AdjacentCancellation

def fixtureFunction (family q : Nat) : Nat :=
  if family = 0 then 1
  else if family = 1 then q
  else (q * q + 3 * q + 1) % 17

def fixturePrefix (family n : Nat) : Nat :=
  sumOn (fixtureFunction family) (List.range' 1 n)

def truth (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def main : IO Unit := do
  for n in List.range 65 do
    for left in List.range' 1 (n + 2) do
      let blocks := (grouped n (fun _ => 0) left).blocks
      let indices := List.range' left (n + 1 - left)
      for family in List.range 3 do
        let f := fixtureFunction family
        let S := fixturePrefix family
        let result := endpoint n f left
        let directValue := sumOn (divisorTerm n f) indices
        let current := sumOn (fun k => S (n / k)) indices
        let previous := sumOn (fun k => S ((n - 1) / k)) indices
        IO.println s!"S {n} {left} {family} {result.value} {directValue} {current} {previous} {current-previous} {result.guardTests} {result.functionEvals} {result.calls} {blocks.length} {indices.length}"
        for (index, block) in blocks.zipIdx |>.map (fun (b, i) => (i, b)) do
          let blockIndices := List.range' block.left (block.right - block.left + 1)
          let blockDirect := sumOn (divisorTerm n f) blockIndices
          let blockCurrent := sumOn (fun k => S (n / k)) blockIndices
          let blockPrevious := sumOn (fun k => S ((n - 1) / k)) blockIndices
          IO.println s!"B {n} {left} {family} {index} {block.left} {block.right} {block.quotient} {truth (block.quotient*block.right=n)} {blockValue n f block} {blockDirect} {blockCurrent} {blockPrevious} {blockCurrent-blockPrevious}"
  for n in List.range' 1 64 do
    for k in List.range (n + 3) do
      let q := n / k
      let previous := (n - 1) / k
      IO.println s!"A {n} {k} {q} {previous} {truth (k ∣ n)} {q-previous} {truth (q = previous + truth (k ∣ n))}"
