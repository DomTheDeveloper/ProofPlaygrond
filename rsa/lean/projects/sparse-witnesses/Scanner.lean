import Rank

namespace SparseWitness
open OrderSearch

structure Run where
  factor : Option Nat
  steps : Nat
deriving DecidableEq, Repr

abbrev Proper (n g : Nat) := 1<g ∧ g<n

def square (n x : Nat) := x*x%n
def probe (n x : Nat) := (2*x+(n-1)).gcd n

def walk (n : Nat) : Nat → Nat → Run
  | 0, _ => ⟨none,0⟩
  | fuel+1, x =>
    let y := square n x
    let g := probe n y
    if Proper n g then ⟨some g,1⟩ else
      let tailRun := walk n fuel y
      ⟨tailRun.factor, tailRun.steps+1⟩

def scan (n : Nat) := walk n (n.log2+1) (2%n)

theorem walk_bound (n fuel x : Nat) : (walk n fuel x).steps≤fuel := by
  induction fuel generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    simp only [walk]
    split
    · simp
    · exact Nat.succ_le_succ (ih (square n x))

theorem scan_bound (n : Nat) : (scan n).steps≤n.log2+1 := walk_bound _ _ _

theorem walk_sound {n fuel x g : Nat} (found : (walk n fuel x).factor=some g) :
    Proper n g ∧ g∣n := by
  induction fuel generalizing x with
  | zero => simp [walk] at found
  | succ t ih =>
    simp only [walk] at found
    split at found
    next proper =>
      injection found with eq
      subst g
      exact ⟨proper,Nat.gcd_dvd_right _ _⟩
    next => exact ih found

theorem square_at (n j : Nat) : square n (2^(2^j)%n)=2^(2^(j+1))%n := by
  rw [Nat.pow_succ 2 j,Nat.mul_two,Nat.pow_add]
  exact (Nat.mul_mod _ _ _).symm

private theorem gcd_residue (a n : Nat) : a.gcd n=(a%n).gcd n := by
  rw [Nat.gcd_comm a n,Nat.gcd_rec n a]

theorem probe_at {n : Nat} (pos : 0<n) (j : Nat) :
    probe n (2^(2^j)%n)=(2^(2^j+1)-1).gcd n := by
  let Y := 2^(2^j)
  have py : 0<Y := Nat.two_pow_pos _
  change (2*(Y%n)+(n-1)).gcd n=(Y*2-1).gcd n
  apply (gcd_residue _ n).trans
  apply Eq.trans _ (gcd_residue _ n).symm
  apply congrArg (fun x => Nat.gcd x n)
  calc
    _ = ((2*(Y%n))%n+(n-1))%n := (Nat.mod_add_mod _ _ _).symm
    _ = (2*Y+(n-1))%n := by rw [Nat.mul_mod_mod,Nat.mod_add_mod]
    _ = ((Y*2-1)+n)%n := by congr 1; omega
    _ = _ := Nat.add_mod_right _ _

private theorem walk_hit {n : Nat} (pos : 0<n) (j fuel : Nat)
    (hit : Proper n ((2^(2^(j+fuel+1)+1)-1).gcd n)) :
    ∃ g, (walk n (fuel+1) (2^(2^j)%n)).factor=some g := by
  induction fuel generalizing j with
  | zero =>
    have win : Proper n (probe n (square n (2^(2^j)%n))) := by
      rw [square_at,probe_at pos]; simpa using hit
    simp only [walk]
    rw [if_pos win]
    exact ⟨_,rfl⟩
  | succ t ih =>
    simp only [walk]
    split
    · exact ⟨_,rfl⟩
    · rw [square_at]
      apply ih
      simpa only [Nat.add_assoc,Nat.add_comm 1 t] using hit

private theorem walk_extend {n f x g : Nat} (extra : Nat)
    (found : (walk n f x).factor=some g) : (walk n (f+extra) x).factor=some g := by
  induction f generalizing x with
  | zero => simp [walk] at found
  | succ t ih =>
    rw [Nat.succ_add]
    simp only [walk] at found ⊢
    by_cases h : Proper n (probe n (square n x))
    · rw [if_pos h] at found ⊢; exact found
    · rw [if_neg h] at found ⊢; exact ih found

theorem scan_complete_at {n k : Nat} (np : 0<n) (kp : 0<k) (budget : k≤n.log2+1)
    (hit : Proper n ((2^(2^k+1)-1).gcd n)) :
    ∃ g, (scan n).factor=some g ∧ Proper n g ∧ g∣n := by
  cases k with
  | zero => omega
  | succ t =>
    obtain ⟨g,found⟩ := walk_hit np 0 t (by simpa using hit)
    simp only [Nat.pow_zero,Nat.pow_one] at found
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le budget
    have done : (scan n).factor=some g := by unfold scan; rw [hz]; exact walk_extend z found
    exact ⟨g,done,walk_sound done⟩

/-- A bit-length-limited scan finds a proper divisor on the whole order family,
including parameters for which its chosen witness is suboptimal. -/
theorem scan_family {h m p q : Nat} (ph : 0<h) (large : 2<firstOrder (2^h) m)
    (hp : Prime p) (hq : Prime q) (ne : p≠q) (qbig : 2<q) (qodd : q%2=1)
    (rp : IsOrder p (firstOrder (2^h) m)) (sq : IsOrder q (secondOrder (h*(2*m+1)))) :
    ∃ g, (scan (p*q)).factor=some g ∧ Proper (p*q) g ∧ g∣p*q := by
  let k := h*(2*m+1)
  let r := firstOrder (2^h) m
  let s := secondOrder k
  have form : (2^h+1)*r=2^k+1 := quotient_form h m
  have succ : s+1=2^k := by dsimp [s,secondOrder]; have := Nat.two_pow_pos k; omega
  have ap := Nat.one_lt_two_pow (n:=h) (by omega)
  have mult := Nat.mul_le_mul_right r (show 2≤2^h+1 by omega)
  have sp : 2<s := by change 2<r at large; omega
  have split := (hit_iff_separates hp hq ne rp sq _).mpr (hit_at_plus form succ sp)
  have nq := Nat.mul_le_mul_right q hp.1
  have np : 0<p*q := by omega
  have bound := order_le_modulus qbig qodd sq
  change s≤q at bound
  have cap := (Nat.le_log2 (show p*q≠0 by omega)).mpr (show 2^k≤p*q by omega)
  apply scan_complete_at np (Nat.mul_pos ph (by omega : 0<2*m+1)) (by omega)
  exact split

def factorPair (n : Nat) : Option (Nat × Nat) :=
  (scan n).factor.map (fun g => (g,n/g))

theorem factor_pair_family {h m p q : Nat} (ph : 0<h) (large : 2<firstOrder (2^h) m)
    (hp : Prime p) (hq : Prime q) (ne : p≠q) (qbig : 2<q) (qodd : q%2=1)
    (rp : IsOrder p (firstOrder (2^h) m)) (sq : IsOrder q (secondOrder (h*(2*m+1)))) :
    factorPair (p*q)=some (p,q) ∨ factorPair (p*q)=some (q,p) := by
  obtain ⟨g,found,good,div⟩ := scan_family ph large hp hq ne qbig qodd rp sq
  have pp := hp.1
  rcases prime_pair_divisors hp hq div with a|a|a|a
  · obtain ⟨lo,_⟩ := good; omega
  · left; subst g; simp [factorPair,found,Nat.mul_div_cancel_left q (by omega : 0<p)]
  · right; subst g; simp [factorPair,found,Nat.mul_div_cancel p (by omega : 0<q)]
  · obtain ⟨_,hi⟩ := good; omega

theorem concrete_run : scan 4650022268711=⟨some 2446753,15⟩ := by
  have nz : 4650022268711≠0 := by decide
  have lo := (Nat.le_log2 nz (k:=42)).mpr (by decide)
  have up : ¬43≤(4650022268711:Nat).log2 := fun h =>
    Nat.not_le_of_lt (by decide : 4650022268711<2^43) ((Nat.le_log2 nz).mp h)
  have bits : (4650022268711:Nat).log2=42 := by omega
  rw [scan,bits]
  decide

end SparseWitness
#print axioms SparseWitness.scan_bound
#print axioms SparseWitness.scan_family
#print axioms SparseWitness.factor_pair_family
#print axioms SparseWitness.concrete_run
