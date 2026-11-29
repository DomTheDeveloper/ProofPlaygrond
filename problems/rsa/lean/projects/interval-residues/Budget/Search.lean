import Std.Data.TreeMap
import Init.Data.Nat.PowMod
import Init.Data.Nat.Sqrt.Basic

namespace Budget.Search

def powers (N : Nat) (bases : List Nat) (s : Nat) := bases.map (fun a => Nat.powMod a s N)
def mulVec (N : Nat) (xs ys : List Nat) := List.zipWith (fun x y => (x*y)%N) xs ys

/-- Forward table lookup uses no modular inverses. When powers repeat, the last
baby index gives the smallest compatible offset in a partial final block. -/
def hasSum (N : Nat) (bases : List Nat) (target : List Nat) (lo width : Nat) : Bool := Id.run do
  if width=0 then return false
  let step := (width-1).sqrt+1
  let mut table : Std.TreeMap (List Nat) Nat := {}
  let mut baby := target
  for r in [:step] do
    table := table.insert baby r
    baby := mulVec N baby bases
  let stride := powers N bases step
  let mut giant := powers N bases (lo+(step-1))
  for k in [:(width+step-1)/step] do
    if let some r := table[giant]? then
      if k*step+(step-1-r)<width then return true
    giant := mulVec N giant stride
  return false

def bisect (N : Nat) (bases target : List Nat) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if hi≤lo then lo else
      let mid := (lo+hi)/2
      if hasSum N bases target lo (mid-lo+1) then bisect N bases target fuel lo mid
      else bisect N bases target fuel (mid+1) hi

def checkSum (N s : Nat) : Option (Nat×Nat) :=
  let d := (s*s-4*N).sqrt
  let small := (s-d)/2
  let large := (s+d)/2
  if 1<small ∧ small≤large ∧ large*small=N then some (large,small) else none

theorem checkSum_sound {N s p q : Nat} (h : checkSum N s=some (p,q)) :
    1<q ∧ q≤p ∧ p*q=N := by
  dsimp +zetaHave only [checkSum] at h
  split at h
  · rename_i ok
    obtain ⟨hp,hq⟩ := Prod.mk.inj (Option.some.inj h)
    rw [←hp,←hq]
    exact ok
  · cases h

def splitBalanced (N : Nat) (bases : List Nat) : Option (Nat×Nat) :=
  let lo := (4*N-1).sqrt+1
  let hi := (9*N/2).sqrt
  let target := powers N bases (N+1)
  if hi<lo ∨ !hasSum N bases target lo (hi-lo+1) then none else
    checkSum N (bisect N bases target ((hi-lo).log2+1) lo hi)

theorem splitBalanced_sound {N p q : Nat} {bases : List Nat}
    (h : splitBalanced N bases=some (p,q)) : 1<q ∧ q≤p ∧ p*q=N := by
  dsimp +zetaHave only [splitBalanced] at h
  split at h
  · contradiction
  · exact checkSum_sound h

theorem public_examples :
    splitBalanced 667 [2,3,5,7]=some (29,23) ∧
    splitBalanced 1591 [2,3,5,7]=some (43,37) ∧
    splitBalanced 2501 [2,3,5,7]=some (61,41) := by decide +kernel

end Budget.Search

#print axioms Budget.Search.checkSum_sound
#print axioms Budget.Search.splitBalanced_sound
#print axioms Budget.Search.public_examples
