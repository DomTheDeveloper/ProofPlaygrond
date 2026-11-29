import Std

/-! Quadratic trace selectors and a checked proper-divisor return type. -/
namespace LucasProbes

def tracePair (n t e : Nat) : Nat × Nat :=
  ((List.range (e.log2+1)).reverse).foldl (fun z i =>
    let v := z.1
    let w := z.2
    let mixed := (v*w+n-(t%n))%n
    if e/(2^i)%2 = 1 then (mixed,(w*w+2*n-2)%n)
    else ((v*v+2*n-2)%n,mixed)) (2%n,t%n)

def diff (n t e : Nat) := ((tracePair n t e).1+2*n-2)%n

def Divisor (n : Nat) := {d : Nat // 1 < d ∧ d < n ∧ d ∣ n}

def proper (n v : Nat) : Option (Divisor n) :=
  let g := Nat.gcd n v
  if h : 1 < g ∧ g < n then some ⟨g,h.1,h.2,Nat.gcd_dvd_left _ _⟩ else none

def testRemaining (n t : Nat) : List Nat → Option (Divisor n)
  | [] => none
  | e::es =>
    match proper n (diff n t e) with
    | some d => some d
    | none => testRemaining n t es

def search (n E : Nat) (es : List Nat) : List Nat → Option (Divisor n)
  | [] => none
  | t::ts =>
    let v := diff n t E
    if Nat.gcd n v = 1 then search n E es ts
    else match proper n v with
    | some d => some d
    | none =>
      match testRemaining n t es with
      | some d => some d
      | none => search n E es ts

def divided (p : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v%p = 0 then v/p :: divided p k (v/p) else []

def split (n : Nat) : Option (Divisor n) :=
  let b := n.log2+1
  let ds := (List.range (b-1)).map (·+2)
  let E := ds.foldl Nat.lcm 1
  let primes := ds.filter fun p => ((List.range (p-2)).all fun j => p%(j+2) != 0)
  let es := primes.flatMap (fun p => divided p (b.log2+1) E)
  search n E es ((List.range b).map (·+3))

theorem returned_divisor {n : Nat} {d : Divisor n} (_ : split n = some d) :
    1 < d.val ∧ d.val < n ∧ d.val ∣ n := d.property

#eval (split 5753023).map Subtype.val
#print axioms returned_divisor
end LucasProbes
