import Mathlib.Data.Nat.Factors
/-! Scalar executable reference for the cutoff and linear-form cover. The checked
driver validates every split and uses mathlib's prime-factor list on exhaustion.
Harvey's covering theorem and the faster Python multipoint schedule are external
to this file. The proved output theorem holds for every proposed splitter. -/
namespace HarveyReference

def rootBisect (n e : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if lo+1 ≥ hi then hi else
    let m := (lo+hi)/2
    if m^e < n then rootBisect n e fuel m hi else rootBisect n e fuel lo m

def ceilRoot (n e : Nat) : Nat :=
  if n ≤ 1 then n else rootBisect n e (n.log2+3) 0 (n+1)

def ceilSqrt (n : Nat) : Nat :=
  let s := n.sqrt
  if s*s = n then s else s+1

def divisor? (n d : Nat) : Option Nat :=
  if 1 < d ∧ d < n ∧ n % d = 0 then some d else none

def recover (n a b u : Nat) : Option Nat := Id.run do
  let v := 4*a*b*n
  if u*u < v then return none
  let s := (u*u-v).sqrt
  if s*s ≠ u*u-v then return none
  for t in [u-s, u+s] do
    if t % (2*a) = 0 then
      if let some d := divisor? n (t/(2*a)) then return some d
  return none

def scalarCover (n : Nat) : Option Nat := Id.run do
  if n ≤ 3 then return none
  if n%2 = 0 then return some 2
  let s := n.sqrt
  if s*s = n then return some s
  if let some d := recover n 1 1 (2*(s+1)) then return some d
  let r := ceilRoot n 5
  let m := r
  let bound := min s (max (ceilRoot n 3) (ceilSqrt ((n+r-1)/r)))
  for d in [2:bound+1] do
    if n%d = 0 then return some d
  if bound = s then return none
  for a in [1:r+1] do
    for b in [1:r/a+1] do
      let c := ceilSqrt (4*a*b*n)
      let last := ((n-1)/((4*r*m)^2*a*b)).sqrt
      for j in [0:last+1] do
        for i in [0:m] do
          if let some d := recover n a b (c+j*m+i) then return some d
  return none

def checked (probe : Nat → Option Nat) : Nat → Nat → List Nat
  | 0, n => n.primeFactorsList
  | f+1, n =>
    match probe n with
    | none => n.primeFactorsList
    | some d =>
      if 1 < d ∧ d < n ∧ d ∣ n then checked probe f d ++ checked probe f (n/d)
      else n.primeFactorsList

theorem checked_correct (probe : Nat → Option Nat) (fuel n : Nat) (hn : n ≠ 0) :
    (checked probe fuel n).prod = n ∧ ∀ p ∈ checked probe fuel n, Nat.Prime p := by
  have base (v : Nat) (hv : v ≠ 0) :
      v.primeFactorsList.prod = v ∧ ∀ p ∈ v.primeFactorsList, Nat.Prime p :=
    ⟨Nat.prod_primeFactorsList hv, fun _ h => Nat.prime_of_mem_primeFactorsList h⟩
  induction fuel generalizing n with
  | zero => exact base n hn
  | succ f ih =>
    unfold checked
    split
    · exact base n hn
    · rename_i d hd
      split
      · rename_i guard
        obtain ⟨lower, less, divides⟩ := guard
        have pos : 0 < n/d := Nat.div_pos (by omega) (by omega)
        obtain ⟨pl, ql⟩ := ih d (by omega)
        obtain ⟨pr, qr⟩ := ih (n/d) (by omega)
        refine ⟨by rw [List.prod_append, pl, pr, Nat.mul_div_cancel' divides], ?_⟩
        intro p hp
        rcases List.mem_append.mp hp with l | r
        · exact ql p l
        · exact qr p r
      · exact base n hn

def factor (n : Nat) : List Nat := checked scalarCover (n.log2+1) n

theorem factor_correct (n : Nat) (hn : n ≠ 0) :
    (factor n).prod = n ∧ ∀ p ∈ factor n, Nat.Prime p :=
  checked_correct _ _ _ hn

#eval ([1, 2, 49, 2310, 10403, 6887, 2047, 6952037,
  678807865297, 921972410479, 600851475143, 1000000016000000063] : List Nat).map
    (fun n => (n, (factor n).mergeSort))
#print axioms factor_correct
end HarveyReference
