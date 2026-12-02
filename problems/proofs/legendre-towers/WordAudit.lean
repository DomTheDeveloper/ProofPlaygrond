import Std

/-! Coefficient audit for the polynomial Legendre tower law.
Formalization by Dominic Aziz Dabish with Codex. The analytic transfer
theorem used in the accompanying proof belongs to @antanairesis. -/
namespace LegendreWordAudit

abbrev Word := List Bool   -- false for dt/t, true for dt/(1-t)
def depth (w : Word) := w.count true

inductive Interleaves : Word → Word → Word → Prop where
  | nil : Interleaves [] [] []
  | left (a : Bool) : Interleaves u v w → Interleaves (a::u) v (a::w)
  | right (a : Bool) : Interleaves u v w → Interleaves u (a::v) (a::w)

theorem depth_add {u v w : Word} (h : Interleaves u v w) :
    depth w = depth u + depth v := by
  induction h with
  | nil => decide
  | left a h ih => cases a <;> simp_all [depth] <;> omega
  | right a h ih => cases a <;> simp_all [depth] <;> omega

def shuffles : Word → Word → List Word
  | [], v => [v]
  | a::u, [] => [a::u]
  | a::u, b::v =>
    ((shuffles u (b::v)).map (a::·)) ++ ((shuffles (a::u) v).map (b::·))
termination_by u v => u.length + v.length

def letters (indices : List Nat) : Word :=
  indices.reverse.flatMap (fun i => List.replicate (i-1) false ++ [true])

def decode (w : Word) : List Nat :=
  (w.foldl (fun ((e, done) : Nat × List Nat) bit =>
    if bit then (1, e::done) else (e+1,done)) (1,[])).2

def gamma : List Nat → Int
  | [1] => -1 | [2] => 2 | [1,1] => -1 | [1,2] => 3 | [2,1] => -3 | _ => 0

def atoms (s : Int) : List (Int × Word) :=
  (List.range 3).flatMap (fun h =>
    [(1, (1:Int)), (2,s)].map (fun (e,c) =>
      ((-1:Int)^h*c, letters (List.replicate h 2 ++ [e]))))

def words (s : Int) : Nat → List (Int × Word)
  | 0 => [(1,[])]
  | j+1 => (words s j).flatMap (fun (a,u) =>
    (atoms s).flatMap (fun (b,v) =>
      if depth u + depth v > 3 then [] else
        (shuffles u v).map (fun w => (a*b,w))))

def prefixProduct : List Nat → List (Int × List Nat)
  | [] => [(1,[]),(-1,[1])]
  | [a] => [(1,[a]),(-1,[a+1])]
  | _ => []

def contribution (j : Nat) (s : Int) (cw : Int × Word) : Int × Int := Id.run do
  let (c,w) := cw
  let idx := decode w
  let v := idx.dropLast
  let e := idx.getLast!
  let sign : Int := (-1:Int)^(j+1)
  let inside := ((prefixProduct v).map (fun (m,u) =>
    if s == 1 then m*gamma (u++[e+1])
    else m*(gamma (u++[e])-gamma (u++[e+1])))).sum
  return if s == 1 then (sign*c*gamma v,sign*c*inside) else (0,c*inside)

def moment (j : Nat) (s : Int) : Int × Int :=
  ((words s j).map (contribution j s)).foldl (fun (a,b) (c,d) => (a+c,b+d)) (0,0)

set_option maxRecDepth 4096 in
theorem signature_table :
    ([1,2,3,4].map (fun j => moment j 1)) = [(-4,-1),(2,-6),(-6,0),(0,0)] ∧
    ([1,2,3,4].map (fun j => moment j (-1))) = [(0,5),(0,-8),(0,0),(0,0)] := by
  decide +kernel

#print axioms depth_add
#print axioms signature_table
end LegendreWordAudit
