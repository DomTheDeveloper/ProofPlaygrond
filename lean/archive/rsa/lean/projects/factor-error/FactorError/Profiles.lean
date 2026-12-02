import FactorError.Direction

namespace FactorError.Profiles
set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Square residues modulo an odd prime power, including zero. -/
def squareCount (p e : ℕ) :=
  1 + ((List.range (e+1)).filter fun j => decide (0<j ∧ j%2=e%2)).foldl
    (fun a j => a+(p^j-p^(j-1))/2) 0

def localCount (p e : ℕ) (qr : Bool) :=
  if !qr then (p-1)*p^(e-1)/2
  else if e=1 then (p+1)/2 else (p-3)*p^(e-1)/2 + 2*squareCount p (e-2)

def squareBits (m : ℕ) := (List.range m).foldl (fun a i => a ||| (1 <<< (i*i%m))) 0

def enumCount (m n : ℕ) :=
  let mask := squareBits (2*m)
  ((List.range m).filter fun h => mask.testBit ((h*h%(2*m)+2*m-n%(2*m))%(2*m))).length

def primePowers : List (ℕ × ℕ) :=
  [(3,1),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(5,2),(29,1),(31,1),
   (37,1),(41,1),(43,1),(47,1),(7,2),(3,4),(11,2),(3,2)]

def localCheck (p e : ℕ) :=
  let m := p^e
  (List.range (2*m)).all fun n => !(n.gcd (2*m)==1) ||
    enumCount m n == localCount p e (Nat.powMod n ((p-1)/2) p == 1)

/-- Finite equality for every unit in every odd modulus used by either portfolio. -/
theorem checked_local_images : primePowers.all (fun pe => localCheck pe.1 pe.2) = true := by
  decide +kernel
theorem two_adic_cap : (List.range 16).all (fun n => !(n.gcd 16==1) || decide (enumCount 8 n ≤ 2)) = true := by decide

/-- Published general modular-hyperbola cardinality, with a finite kernel check above. -/
def PublishedLocalFormula : Prop :=
  ∀ p e n, Nat.Prime p → Odd p → 0<e → n.Coprime (2*p) →
    enumCount (p^e) n = localCount p e (Nat.powMod n ((p-1)/2) p == 1)

structure Layout where
  left : List ℕ
  right : List ℕ
  k : ℕ
  l : ℕ
deriving DecidableEq

def flags := [3,5,7,11,13,17]
def cap (mask m : ℕ) : ℕ :=
  if m=8 then 2 else
    match primePowers.find? (fun pe => pe.1^pe.2 == m) with
    | none => 2*m
    | some (p,e) =>
      if p ∈ flags then localCount p e (mask.testBit (flags.idxOf p))
      else max (localCount p e true) (localCount p e false)

def admits (budget width mask : ℕ) (plan : Layout) :=
  let mods := plan.left++plan.right
  decide (mods.Pairwise Nat.Coprime ∧
    tableCost plan.k plan.l ((plan.left.map (cap mask)).prod) ((plan.right.map (cap mask)).prod) ≤ budget ∧
    width ≤ tableWidth plan.k plan.l plan.left.prod plan.right.prod)

def allProfiles (budget width : ℕ) (plans : List Layout) :=
  (List.range 64).all fun mask => plans.any (admits budget width mask)

def positionBound (b : ℕ) := 3*2^(b-2) - Nat.sqrt (2^(2*b-1))
def quarter (w : ℕ) := (w+3)/4

def layouts65536 : List Layout := [
  ⟨[81, 25, 7, 11, 13],[8, 17, 19, 23, 31],4,1⟩,
  ⟨[8, 5, 7, 11, 13, 17],[3, 19, 23, 29, 31],8,1⟩,
  ⟨[25, 49, 11, 13],[8, 3, 17, 19, 23, 29],7,1⟩,
  ⟨[8, 81, 49, 11, 13],[5, 17, 19, 23, 29],3,1⟩,
  ⟨[25, 13, 17, 19],[8, 3, 7, 23, 29, 31],7,2⟩,
  ⟨[8, 81, 7, 11, 13],[5, 17, 19, 23, 29],16,1⟩,
  ⟨[81, 25, 11, 13],[8, 49, 17, 19, 23],13,1⟩,
  ⟨[49, 17, 19],[8, 3, 5, 11, 13, 23, 31],26,1⟩,
  ⟨[8, 49, 121, 13],[3, 5, 17, 19, 23, 31],3,1⟩]
theorem width_65536 : allProfiles 65536 4260181445520 layouts65536 = true := by decide +kernel

def layouts1048576 : List Layout := [
  ⟨[8, 25, 49, 11, 13, 19],[3, 17, 23, 29, 31, 43],5,1⟩,
  ⟨[8, 81, 25, 7, 11, 17, 19],[13, 23, 29, 37, 41],3,1⟩,
  ⟨[8, 81, 5, 7, 11, 17, 19],[13, 23, 29, 37, 43],10,1⟩,
  ⟨[8, 5, 7, 11, 13, 17, 19, 23],[3, 29, 31, 37, 43],1,5⟩,
  ⟨[81, 25, 49, 11, 13],[8, 17, 19, 23, 29, 31],14,1⟩,
  ⟨[8, 5, 49, 11, 17, 19],[3, 13, 23, 29, 37, 43],15,1⟩,
  ⟨[8, 81, 49, 121, 17],[5, 13, 19, 23, 31, 37],5,1⟩,
  ⟨[8, 25, 7, 121, 13, 17],[3, 19, 23, 29, 31, 37],4,1⟩,
  ⟨[8, 81, 5, 49, 11, 13, 17],[19, 23, 29, 31, 37],3,1⟩,
  ⟨[8, 25, 7, 11, 13, 23],[3, 17, 19, 29, 31, 47],30,1⟩]
theorem width_1048576 : allProfiles 1048576 4034966516140560 layouts1048576 = true := by decide +kernel

theorem fixed_layouts :
    allProfiles 64800 2074763691000 [⟨[9,25,7,11,13],[8,17,19,23,31],6,1⟩] = true ∧
    allProfiles 1048320 1973515222879200 [⟨[8,9,25,7,11,13,19],[17,23,29,31,41],5,1⟩] = true := by decide +kernel

theorem bit_boundaries :
    positionBound 45 ≤ 2074763691000 ∧ quarter (positionBound 47) ≤ 2074763691000 ∧
    positionBound 55 ≤ 1973515222879200 ∧ quarter (positionBound 57) ≤ 1973515222879200 ∧
    positionBound 46 ≤ 4260181445520 ∧ quarter (positionBound 48) ≤ 4260181445520 ∧
    positionBound 56 ≤ 4034966516140560 ∧ quarter (positionBound 58) ≤ 4034966516140560 ∧
    2^44/8 ≤ 4260181445520 ∧ 2^46/32 ≤ 4260181445520 ∧
    2^54/8 ≤ 4034966516140560 ∧ 2^56/32 ≤ 4034966516140560 := by decide +kernel
end FactorError.Profiles
