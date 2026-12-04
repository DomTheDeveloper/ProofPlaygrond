import Init

/-!
# The N−1 projection of two local group orders
Dom the Developer

This module verifies the number-theoretic part for any natural p,q>1.
An application to multiplicative orders provides the divisibility hypotheses
using finite group theory. No primality or randomness is needed here.
-/
namespace ProjectedOrders

private theorem predecessor_left {p q : Nat} (hp : 1<p) (hq : 1<q) :
    Nat.gcd (p*q-1) (p-1) = Nat.gcd (p-1) (q-1) := by
  cases p with
  | zero => omega
  | succ a =>
    cases q with
    | zero => omega
    | succ b =>
      change Nat.gcd ((a+1)*(b+1)-1) a = Nat.gcd a b
      have expand : (a+1)*(b+1)-1 = b + (b+1)*a := by
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm a (b+1)]
        omega
      rw [expand]
      calc
        _ = Nat.gcd b a := Nat.gcd_add_mul_right_left a b (b+1)
        _ = Nat.gcd a b := Nat.gcd_comm _ _

/-- The public exponent N−1 cuts the same common part out of both local predecessor orders. -/
theorem predecessor_gcd {p q : Nat} (hp : 1<p) (hq : 1<q) :
    Nat.gcd (p*q-1) (p-1) = Nat.gcd (p-1) (q-1) ∧
    Nat.gcd (p*q-1) (q-1) = Nat.gcd (p-1) (q-1) := by
  refine ⟨predecessor_left hp hq,?_⟩
  calc
    _ = Nat.gcd (q*p-1) (q-1) := by rw [Nat.mul_comm p q]
    _ = Nat.gcd (q-1) (p-1) := predecessor_left hq hp
    _ = _ := Nat.gcd_comm _ _

/-- After removing the shared component, the two predecessor quotients are coprime. -/
theorem reduced_coprime {p q : Nat} (hp : 1<p) :
    let g := Nat.gcd (p-1) (q-1)
    Nat.Coprime ((p-1)/g) ((q-1)/g) := by
  apply Nat.gcd_div_gcd_div_gcd_of_pos_left
  omega

/-- Quotienting each predecessor by the gcd with N−1 gives coprime orders. -/
theorem projected_coprime {p q : Nat} (hp : 1<p) (hq : 1<q) :
    Nat.Coprime ((p-1)/Nat.gcd (p*q-1) (p-1)) ((q-1)/Nat.gcd (p*q-1) (q-1)) := by
  obtain ⟨hpG,hqG⟩ := predecessor_gcd hp hq
  rw [hpG,hqG]
  exact reduced_coprime hp

/-- Any two orders dividing these two quotient group sizes have gcd one. -/
theorem projected_periods_coprime {p q d e : Nat} (hp : 1<p) (hq : 1<q)
    (hd : d ∣ (p-1)/Nat.gcd (p*q-1) (p-1))
    (he : e ∣ (q-1)/Nat.gcd (p*q-1) (q-1)) : Nat.Coprime d e := by
  have h := projected_coprime hp hq
  have hdiv := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d e) hd)
    (Nat.dvd_trans (Nat.gcd_dvd_right d e) he)
  change Nat.gcd _ _ = 1 at h
  rw [h] at hdiv
  exact Nat.dvd_one.mp hdiv

/-- Equal projected periods are possible only at the identity. -/
theorem common_period_is_one {p q d e : Nat} (hp : 1<p) (hq : 1<q)
    (hd : d ∣ (p-1)/Nat.gcd (p*q-1) (p-1))
    (he : e ∣ (q-1)/Nat.gcd (p*q-1) (q-1)) (same : d=e) : d=1 ∧ e=1 := by
  subst e
  have h := projected_periods_coprime hp hq hd he
  change Nat.gcd d d = 1 at h
  rw [Nat.gcd_self] at h
  exact ⟨h,h⟩

example : Nat.gcd (101*151-1) (101-1) = 50 ∧ Nat.gcd (101*151-1) (151-1) = 50 ∧
    Nat.Coprime ((101-1)/50) ((151-1)/50) := by decide

end ProjectedOrders
