import SparsePrefix

/-! Fixed bounded executable checks. Public byline: Dom the Developer. -/

open CertifiedCollision.SparsePrefix

def codeBits : Nat → Nat → List Bool
  | 0, _ => []
  | depth + 1, code => lowBit code :: codeBits depth (code / 2)

/-- Independent modular-prefix reference, without partitioning or trie lookup. -/
def directPrefix (level code : Nat) : List Entry → Nat
  | [] => 0
  | entry :: entries =>
      (if entry.1 % (2 ^ level) == code then entry.2 else 0) +
        directPrefix level code entries

def denseTotal (depth : Nat) (entries : List Entry) : Nat :=
  sumRange (fun code => directPrefix depth code entries) (2 ^ depth)

def toyEntries (family depth : Nat) : List Entry :=
  let extent := 2 ^ depth
  match family with
  | 0 => []
  | 1 => [(extent - 1, 7)]
  | 2 => (List.range extent).map fun code => (code, (3 * code + 1) % 7)
  | 3 => ((List.range extent).filter fun code =>
      decide ((code * code + 3 * code + 1) % 11 < 2)).map fun code =>
        (code, (code + 2) % 5)
  | 4 => [(0, 2), (0, 5), (extent - 1, 0), (extent - 1, 3),
      (extent + (extent - 1), 7)]
  | _ =>
      if depth == 0 then [(0, 2), (0, 2)] else
        ((List.range (2 ^ (depth - 1))).filter fun code =>
          decide ((code * code + 1) % 5 ≤ 1)).flatMap fun code =>
            [(2 * code, 1 + code % 3), (2 * code + 1, 1 + code % 3)]

def collisionBits (n : Nat) : Nat := if n == 1 then 0 else (n - 1).log2 + 1

/-- Toy input generation by exhaustive pairs; no unit or factoring algorithm. -/
def collisionEntries (n : Nat) (weighted : Bool) : List Entry :=
  let extent := 2 ^ collisionBits n
  (List.range n).flatMap fun x =>
    ((List.range n).filter fun y => x * x % n == (y * y + 1) % n).map fun y =>
      (x + extent * y, if weighted then 1 + (x + 2 * y) % 5 else 1)

def emitRow (tag : String) (numbers : List Nat) : IO Unit :=
  IO.println (tag ++ " " ++ String.intercalate " " (numbers.map toString))

def emitCase (caseId family parameter depth : Nat) (entries : List Entry) : IO Unit := do
  let result := build depth entries
  let count := entries.length
  emitRow "S" [caseId, family, parameter, depth, count, weight result.trie,
    prefixSum entries [], denseTotal depth entries, result.bitVisits,
    result.terminalVisits, result.branchAdds, branchNodes result.trie,
    result.sparseCalls, occupiedNodes result.trie,
    sumRange (fun level => min (2 ^ level) count) (depth + 1)]
  let mut index := 0
  for entry in entries do
    emitRow "E" [caseId, index, entry.1, entry.2]
    index := index + 1
  match result.trie with
  | .node _ low high =>
      emitRow "B" [caseId, weight low, weight high, if low == high then 1 else 0]
  | _ => pure ()
  for level in List.range (depth + 1) do
    emitRow "W" [caseId, level, width result.trie level, min (2 ^ level) count]
    for code in List.range (2 ^ level) do
      let path := codeBits level code
      emitRow "Q" [caseId, level, code, query result.trie path,
        prefixSum entries path, directPrefix level code entries]

def main : IO Unit := do
  let mut caseId := 0
  for family in List.range 6 do
    for depth in List.range 9 do
      emitCase caseId family depth depth (toyEntries family depth)
      caseId := caseId + 1
  for index in List.range 8 do
    let n := 2 * index + 1
    let depth := 2 * collisionBits n
    emitCase caseId 6 n depth (collisionEntries n false)
    caseId := caseId + 1
    emitCase caseId 7 n depth (collisionEntries n true)
    caseId := caseId + 1
