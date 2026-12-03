import RSA.BoundedRecovery.Affine
import RSA.BoundedRecovery.Costs

/-!
# Prime-pair uniqueness and the finite affine answer

By Dom the Developer. `IsPrime` is the usual elementary positive-divisor
definition, stated explicitly because this edition uses only Lean's Std.
The exactness theorem concerns the finite mathematical specification.
-/

namespace RSA.BoundedRecovery.Affine

def IsPrime (p : Nat) : Prop := 2≤p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

theorem prime_dvd_product (p a b : Nat) (hp : IsPrime p) (h : p∣a*b) :
    p∣a ∨ p∣b := by
  obtain ⟨u,v,hua,hvb,huv⟩ := Nat.dvd_mul.mp h
  have hup : u∣p := by rw [←huv]; exact Nat.dvd_mul_right u v
  rcases hp.2 u hup with hu | hu
  · have hv : v=p := by simpa [hu] using huv
    exact Or.inr (hv ▸ hvb)
  · exact Or.inl (hu ▸ hua)

/-- Positive, nontrivial, ordered splits of a product of two primes are unique. -/
theorem prime_pair_unique (p q r s : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hpq : q≤p) (hr : 2≤r) (hs : 2≤s) (hrs : s≤r)
    (hprod : r*s=p*q) : r=p ∧ s=q := by
  have hp0 : 0<p := by have := hp.1; omega
  have hq0 : 0<q := by have := hq.1; omega
  have hdiv : p∣r*s := by rw [hprod]; exact Nat.dvd_mul_right p q
  rcases prime_dvd_product p r s hp hdiv with hpr | hps
  · obtain ⟨k,hk⟩ := hpr
    have hks : k*s=q := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      grind
    have hsq : s∣q := by rw [←hks]; exact Nat.dvd_mul_left s k
    have seq : s=q := by rcases hq.2 s hsq with h | h <;> omega
    refine ⟨?_,seq⟩
    apply Nat.eq_of_mul_eq_mul_right hq0
    simpa [seq] using hprod
  · obtain ⟨k,hk⟩ := hps
    have hrk : r*k=q := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      grind
    have hrq : r∣q := by rw [←hrk]; exact Nat.dvd_mul_right r k
    have req : r=q := by rcases hq.2 r hrq with h | h <;> omega
    have seq : s=p := by
      apply Nat.eq_of_mul_eq_mul_left hq0
      grind
    omega

theorem prime_pair_unique_int (p q : Nat) (r s : Int)
    (hp : IsPrime p) (hq : IsPrime q) (hpq : q≤p)
    (hr : 2≤r) (hs : 2≤s) (hrs : s≤r)
    (hprod : r*s=(p : Int)*(q : Int)) : r=(p : Int) ∧ s=(q : Int) := by
  have hrc : (r.toNat : Int)=r := by omega
  have hsc : (s.toNat : Int)=s := by omega
  have hprodN : r.toNat*s.toNat=p*q := by
    have hi : (r.toNat : Int)*(s.toNat : Int)=(p : Int)*(q : Int) := by
      rw [hrc,hsc]; exact hprod
    exact_mod_cast hi
  obtain ⟨hrp,hsq⟩ := prime_pair_unique p q r.toNat s.toNat hp hq hpq
    (by omega) (by omega) (by omega) hprodN
  omega

def publicRecover (N n : Nat) : Option (Int × Int) :=
  let m := (n+1)/2
  let ell : Int := (2^(n-1) : Nat)
  let h : Int := (2^n : Nat)-1
  recover (N : Int) (2^m)
    (max ell (((N : Int)+h-1)/h)) (N.sqrt : Int)
    (max ell (((N : Int)+(N.sqrt : Int)-1)/(N.sqrt : Int))) h

theorem verified_ordered_by_root (N : Nat) (r s : Int)
    (hs : 0<s) (hsroot : s≤(N.sqrt : Int)) (hprod : r*s=(N : Int)) : s≤r := by
  have hroot : (N.sqrt : Int)*(N.sqrt : Int)≤(N : Int) := by
    exact_mod_cast Nat.sqrt_le N
  have hsq : s*s≤(N : Int) :=
    Int.le_trans (Int.mul_self_le_mul_self (by omega) hsroot) hroot
  have hmul : s*s≤r*s := by omega
  exact (Int.mul_le_mul_right hs).mp hmul

/-- The public, same-width finite specification returns exactly the ordered
prime pair. No factor-selector or uniqueness property is assumed. -/
theorem same_width_exact_recovery (N n p q : Nat) (hn : 2≤n)
    (hp : IsPrime p) (hq : IsPrime q) (hodd : q%2=1) (horder : q≤p)
    (hpLo : 2^(n-1)≤p) (hpHi : p<2^n)
    (hqLo : 2^(n-1)≤q) (hqHi : q<2^n) (hprod : p*q=N) :
    publicRecover N n=some ((p : Int),(q : Int)) := by
  let m := (n+1)/2
  let ell : Int := (2^(n-1) : Nat)
  let h : Int := (2^n : Nat)-1
  let ql := max ell (((N : Int)+h-1)/h)
  let pl := max ell (((N : Int)+(N.sqrt : Int)-1)/(N.sqrt : Int))
  have hmem : ((p : Int),(q : Int)) ∈ verified (N : Int) (2^m) ql (N.sqrt : Int) pl h :=
    same_width_complete N n p q (by omega) hodd horder hpLo hpHi hqLo hqHi hprod
  obtain ⟨⟨r,s⟩,xs,hxs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hr : recover (N : Int) (2^m) ql (N.sqrt : Int) pl h=some (r,s) := by
    simp [recover,hxs]
  obtain ⟨hsl,hsu,hrl,hru,hrs⟩ := recover_sound (N : Int) (2^m) ql (N.sqrt : Int) pl h r s hr
  have he2 : (2 : Int)≤ell := by
    have hn1 : 1≤n-1 := by omega
    have ht : (2 : Nat)^1≤2^(n-1) := Nat.pow_le_pow_right (by decide) hn1
    have ht' : (2 : Nat)≤2^(n-1) := by simpa using ht
    change (2 : Int)≤((2^(n-1) : Nat) : Int)
    exact_mod_cast ht'
  have hs2 : 2≤s := by dsimp [ql] at hsl; omega
  have hr2 : 2≤r := by dsimp [pl] at hrl; omega
  have hsr := verified_ordered_by_root N r s (by omega) hsu hrs
  have hprodI : (p : Int)*(q : Int)=(N : Int) := by exact_mod_cast hprod
  obtain ⟨hrp,hsq⟩ := prime_pair_unique_int p q r s hp hq horder hr2 hs2 hsr (hrs.trans hprodI.symm)
  change recover (N : Int) (2^m) ql (N.sqrt : Int) pl h=some ((p : Int),(q : Int))
  rw [hr,hrp,hsq]

theorem prime_width_at_least_two (n q : Nat) (hq : IsPrime q) (hhi : q<2^n) :
    2≤n := by
  have hq2 := hq.1
  by_cases hzero : n=0
  · rw [hzero] at hhi
    simp at hhi
    omega
  by_cases hone : n=1
  · rw [hone] at hhi
    simp at hhi
    omega
  omega

/-- The only argument is N; its bit length determines every width parameter. -/
def recoverFromProduct (N : Nat) : Option (Int × Int) :=
  publicRecover N (Costs.factorWidth (Costs.bitLength N))

/-- N-only exact recovery for the complete finite mathematical specification.
The factors and their common width occur solely in the theorem's input promise,
not as arguments to recoverFromProduct. This proves correctness, not speed. -/
theorem product_only_exact_recovery (N n p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hodd : q%2=1) (horder : q≤p)
    (hpLo : 2^(n-1)≤p) (hpHi : p<2^n)
    (hqLo : 2^(n-1)≤q) (hqHi : q<2^n) (hprod : p*q=N) :
    recoverFromProduct N=some ((p : Int),(q : Int)) := by
  have hn := prime_width_at_least_two n q hq hqHi
  have hwidth : Costs.factorWidth (Costs.bitLength N)=n := by
    rw [←hprod]
    exact Costs.equal_factor_width_from_product n p q (by omega) hpLo hpHi hqLo hqHi
  unfold recoverFromProduct
  rw [hwidth]
  exact same_width_exact_recovery N n p q hn hp hq hodd horder hpLo hpHi hqLo hqHi hprod

end RSA.BoundedRecovery.Affine
