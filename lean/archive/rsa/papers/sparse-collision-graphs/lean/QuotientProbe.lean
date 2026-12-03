import QuotientBlocks

/-! Fixed toy quotient-block checks. Public byline: Dom the Developer. -/

open CertifiedCollision.QuotientBlocks

def fixtureFunction (family q : Nat) : Nat :=
  match family with
  | 0 => 1
  | 1 => q
  | _ => (q * q + 3 * q + 1) % 17

def emitQuotientRow (tag : String) (numbers : List Nat) : IO Unit :=
  IO.println (tag ++ " " ++ String.intercalate " " (numbers.map toString))

def main : IO Unit := do
  for n in List.range 65 do
    for left in List.range' 1 (n + 2) do
      for family in List.range 3 do
        let result := grouped n (fixtureFunction family) left
        let expanded := expand result.blocks
        let expected := List.range' left (n + 1 - left)
        emitQuotientRow "S" [n, left, family, result.value,
          direct n (fixtureFunction family) left, result.coveredTerms,
          result.functionEvals, result.calls, result.blocks.length, expanded.length,
          if expanded == expected then 1 else 0]
        let mut index := 0
        for block in result.blocks do
          emitQuotientRow "B" [n, left, family, index, block.left, block.right,
            block.quotient, (block.right - block.left + 1) * fixtureFunction family block.quotient]
          index := index + 1
    for i in List.range' 1 n do
      let q := n / i
      let right := n / q
      let constant := (List.range' i (right - i + 1)).all fun k => n / k == q
      emitQuotientRow "A" [n, i, q, right, n / right, n / (right + 1),
        if constant then 1 else 0]
    for i in List.range 9 do
      for j in List.range 9 do
        emitQuotientRow "H" [n, i, j, (n / i) / j, n / (i * j)]
