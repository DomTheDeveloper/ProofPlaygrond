import BinarySplit

/- Public byline: Dom the Developer. Fixed bounded executable checks only. -/

open CertifiedCollision.SquareHistogram
open CertifiedCollision.CollisionProfile
open CertifiedCollision.BinarySplit

def coveringBits (n : Nat) : Nat :=
  ((List.range 7).find? (fun b => n ≤ 2 ^ b)).getD 6

def fourParityValue (f : Nat → Nat → Nat) (m n : Nat) : Nat :=
  rectangleSum (fun x y => f (2 * x) (2 * y)) (evenLength m) (evenLength n) +
  rectangleSum (fun x y => f (2 * x) (2 * y + 1)) (evenLength m) (oddLength n) +
  rectangleSum (fun x y => f (2 * x + 1) (2 * y)) (oddLength m) (evenLength n) +
  rectangleSum (fun x y => f (2 * x + 1) (2 * y + 1)) (oddLength m) (oddLength n)

def reportCollision (n h : Nat) : IO Unit := do
  let bits := coveringBits n
  let split := binaryCollisionCount n h bits
  let padded := paddedCollisionCount n h (n + 3)
  let four := fourParityValue (shiftedIndicator n h) n n
  let direct := shiftedCount n h
  IO.println s!"C {n} {h} {bits} {split.1} {split.2} {padded} {four} {direct}"

def main : IO Unit := do
  for offset in List.range 32 do
    let n := offset + 1
    for h in List.range n do
      reportCollision n h
    reportCollision n n
    reportCollision n (2 * n + 1)
  for m in List.range 13 do
    for n in List.range 13 do
      let f := fun x y => (x + 1) * (y + 2) % 7
      IO.println s!"R {m} {n} {rectangleSum f m n} {fourParityValue f m n}"
  for n in List.range 65 do
    let f := fun i => (i * i + 3 * i + 1) % 11
    let parity := sumRange (fun i => f (2 * i)) (evenLength n) +
      sumRange (fun i => f (2 * i + 1)) (oddLength n)
    IO.println s!"P {n} {sumRange f n} {parity}"
  for depth in List.range 6 do
    let full := binaryCount (depth + 1) (fun i => (i / 2 + 3) % 7)
    let doubled := 2 * binaryCount depth (fun i => (i + 3) % 7)
    IO.println s!"D {depth} {full} {doubled}"
