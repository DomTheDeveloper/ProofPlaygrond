import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Sqrt

/-! An executable block-product gcd sieve and a specification for batched block evaluations. -/
namespace Antiprime.BlockSieve

/-- The least positive block width covering the fourth root for positive inputs. -/
def width (n : ℕ) : ℕ := if n=0 then 0 else (n-1).sqrt.sqrt+1

theorem width_bounds {n : ℕ} (hn : 0<n) :
    (width n-1)^4 < n ∧ n ≤ (width n)^4 := by
  let r := (n-1).sqrt
  let t := r.sqrt
  have w : width n = t+1 := by simp [width,hn.ne',t,r]
  have a : t*t ≤ r := Nat.sqrt_le _
  have b : r*r ≤ n-1 := Nat.sqrt_le _
  have c : n-1 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have d : r < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have u := Nat.mul_self_le_mul_self a
  have v := Nat.mul_self_le_mul_self (show r+1 ≤ (t+1)*(t+1) by omega)
  rw [w, Nat.add_sub_cancel]
  constructor
  · have h : t*t*(t*t)<n := by omega
    simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h
  · have h : n ≤ ((t+1)*(t+1))*((t+1)*(t+1)) := by omega
    simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h

def block (m j : ℕ) : List ℕ := (List.range m).map (fun i => j*m+i+1)

/-- Both the reference evaluator and a fast batch evaluator can supply this residue. -/
def productMod (n : ℕ) : List ℕ → ℕ
  | [] => 1%n
  | x::xs => (x*productMod n xs)%n

theorem productMod_eq (n : ℕ) (xs : List ℕ) : productMod n xs = xs.prod%n := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [productMod,List.prod_cons,ih,Nat.mul_mod_mod]

def blockResidue (n m j : ℕ) : ℕ := productMod n (block m j)

/-- Every positive integer through m² belongs to one of the m blocks. -/
theorem cover {m x : ℕ} (hm : 0<m) (hx : 0<x) (hsize : x ≤ m*m) :
    ∃ j ∈ List.range m, x ∈ block m j := by
  let k := x-1
  have hk : k < m*m := by dsimp [k]; omega
  have hi : k/m < m := (Nat.div_lt_iff_lt_mul hm).2 hk
  refine ⟨k/m,List.mem_range.mpr hi,List.mem_map.mpr ⟨k%m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  have h := Nat.mod_add_div k m
  have hh : k+1=x := by dsimp [k]; omega
  simpa only [Nat.mul_comm (k/m) m, Nat.add_comm (m*(k/m)) (k%m),h] using hh

def properGcd (n x : ℕ) : Option ℕ :=
  let d := n.gcd x
  if 1 < d ∧ d < n then some d else none

/-- A full gcd is resolved within the block. A unit gcd immediately skips the block. -/
def inspect (n m j residue : ℕ) : Option ℕ :=
  if n.gcd residue = n then (block m j).findSome? (properGcd n)
  else properGcd n residue

def findFactorWith (n m : ℕ) (eval : ℕ → ℕ) : Option ℕ :=
  (List.range m).findSome? (fun j => inspect n m j (eval j))

def factorPair (n d : ℕ) : ℕ × ℕ := (min d (n/d), max d (n/d))

def recoverWith (n : ℕ) (eval : ℕ → ℕ) : Option (ℕ × ℕ) :=
  (findFactorWith n (width n) eval).map (factorPair n)

def recover (n : ℕ) : Option (ℕ × ℕ) :=
  recoverWith n (blockResidue n (width n))

theorem properGcd_sound {n x d : ℕ} (h : properGcd n x = some d) :
    d ∣ n ∧ 1 < d ∧ d < n := by
  change (if 1 < n.gcd x ∧ n.gcd x < n then some (n.gcd x) else none) = some d at h
  split at h
  next hd =>
    cases h
    exact ⟨Nat.gcd_dvd_left _ _,hd⟩
  next => contradiction

theorem findFactorWith_sound {n m d : ℕ} {eval : ℕ → ℕ}
    (h : findFactorWith n m eval = some d) : d ∣ n ∧ 1 < d ∧ d < n := by
  obtain ⟨j,_,hj⟩ := List.exists_of_findSome?_eq_some h
  unfold inspect at hj
  split at hj
  · obtain ⟨x,_,hx⟩ := List.exists_of_findSome?_eq_some hj
    exact properGcd_sound hx
  · exact properGcd_sound hj

theorem inspected_factor {n m j x : ℕ} (hx : x ∈ block m j) (hd : x ∣ n)
    (h1 : 1<x) (hn : x<n) (r : ℕ) (hr : r=(block m j).prod % n) :
    inspect n m j r ≠ none := by
  have hxg : x ∣ n.gcd r := by
    apply Nat.dvd_gcd hd
    rw [hr]
    exact (Nat.dvd_mod_iff hd).mpr (List.dvd_prod hx)
  have hpos : 0 < n := by omega
  have hg : x ≤ n.gcd r := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left r hpos) hxg
  have hle := Nat.gcd_le_left r hpos
  unfold inspect
  split
  · intro h
    have hh := List.findSome?_eq_none_iff.mp h x hx
    have hxg' : n.gcd x = x := Nat.gcd_eq_right hd
    simp [properGcd,hxg',h1,hn] at hh
  · rename_i hne
    have hproper : 1 < n.gcd r ∧ n.gcd r < n := by omega
    simp [properGcd,hproper]

theorem found_when_covered {n m x : ℕ} (hm : 0<m) (hx : 1<x) (hn : x<n)
    (hd : x ∣ n) (hsize : x ≤ m*m) (eval : ℕ → ℕ)
    (heval : ∀ j < m, eval j = (block m j).prod % n) :
    findFactorWith n m eval ≠ none := by
  obtain ⟨j,hj,hxj⟩ := cover hm (by omega : 0<x) hsize
  intro h
  exact inspected_factor hxj hd hx hn (eval j) (heval j (List.mem_range.mp hj))
    (List.findSome?_eq_none_iff.mp h j hj)

private theorem proper_divisor {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p*q) (h1 : 1<d) (hn : d<p*q) : d=p ∨ d=q := by
  by_cases hpd : p ∣ d
  · obtain ⟨k,rfl⟩ := hpd
    have hk : k ∣ q := (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    rcases (Nat.dvd_prime hq).mp hk with rfl | rfl
    · simp
    · omega
  · have hcop := (hp.coprime_iff_not_dvd.mpr hpd).symm
    have hq' := hcop.dvd_of_dvd_mul_left hd
    exact Or.inr ((Nat.dvd_prime hq).mp hq' |>.resolve_left (by omega))

/-- Any evaluator of the correct block residues returns the two ordered primes,
including the repeated-prime case. The input alone determines the block width. -/
theorem recoverWith_prime_pair {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≤ p)
    (eval : ℕ → ℕ)
    (heval : ∀ j < width (q*p), eval j = (block (width (q*p)) j).prod % (q*p)) :
    recoverWith (q*p) eval = some (q,p) := by
  let n := q*p
  let m := width n
  have hq1 := hq.one_lt
  have hp1 := hp.one_lt
  have npos : 0<n := Nat.mul_pos hq.pos hp.pos
  have mpos : 0<m := by simp [m,width,npos.ne']
  have hs := (width_bounds npos).2
  have sq : q*q ≤ n := Nat.mul_le_mul_left q hqp
  have hs' : n ≤ (m*m)*(m*m) := by simpa [m,pow_succ, mul_assoc] using hs
  have qle : q ≤ m*m := Nat.mul_self_le_mul_self_iff.mp (sq.trans hs')
  have qlt : q < n := by simpa [n] using (Nat.mul_lt_mul_of_pos_left hp1 hq.pos)
  have ne := found_when_covered mpos hq1 qlt (dvd_mul_right q p) qle eval heval
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨hdn,h1,hn⟩ := findFactorWith_sound hd
  have hor := proper_divisor hq hp hdn h1 hn
  change (findFactorWith n m eval).map (factorPair n) = _
  rw [hd, Option.map_some]
  rcases hor with rfl | rfl
  · simp [n,factorPair,Nat.mul_div_cancel_left _ hq.pos,min_eq_left hqp,max_eq_right hqp]
  · simp [n,factorPair,Nat.mul_div_cancel _ hp.pos,min_eq_right hqp,max_eq_left hqp]

theorem recover_prime_pair {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≤ p) :
    recover (q*p) = some (q,p) :=
  recoverWith_prime_pair hq hp hqp _ (fun _ _ => productMod_eq ..)

end Antiprime.BlockSieve
