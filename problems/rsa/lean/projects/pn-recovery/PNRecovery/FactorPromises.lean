module
public import PNRecovery.BoundedEstimates
public import PNRecovery.Endpoint
@[expose] public section

/-!
# Explicit factor-size promises imply the certified search brackets

The upper bound on the larger factor is a hypothesis. This file does not
supply that promise for an arbitrary input integer.

Author: Dom the Developer
-/
namespace PNRecovery.FactorPromises

/-- A positive hyperbola point gives an ordered natural factor pair. -/
theorem natural_factorization {N y t : ℕ} (hN : 0<N)
    (heq : y^2=N+t^2) : t<y ∧ (y+t)*(y-t)=N := by
  have hty : t<y := by
    by_contra hn
    have hm := Nat.mul_le_mul (show y≤t by omega) (show y≤t by omega)
    nlinarith only [hm,heq,hN]
  refine ⟨hty,?_⟩
  have hd := Nat.sub_add_cancel hty.le
  nlinarith only [hd,heq]

/-- A supplied upper bound on the larger factor certifies a lower bound on
its partner. The strict product test expresses ceiling division exactly. -/
theorem smaller_factor_lower_bound {N y t B a : ℕ}
    (hN : 0<N) (heq : y^2=N+t^2)
    (hupper : y+t≤B) (hthreshold : B*(a-1)<N) : a≤y-t := by
  have hprod := (natural_factorization hN heq).2
  by_contra hn
  have hd : y-t≤a-1 := by omega
  have hp := Nat.mul_le_mul hupper hd
  rw [hprod] at hp
  omega

/-- Equivalent ceiling-division form for a positive supplied bound. -/
theorem ceiling_factor_bound {N y t B : ℕ}
    (hN : 0<N) (heq : y^2=N+t^2)
    (hB : 0<B) (hupper : y+t≤B) : (N+B-1)/B≤y-t := by
  have hp := (natural_factorization hN heq).2
  have hb := Nat.mul_le_mul_right (y-t) hupper
  rw [hp, Nat.mul_comm B (y-t)] at hb
  have hceil : (N+B-1)/B≤y-t := by
    apply (Nat.div_le_iff_le_mul hB).mpr
    omega
  exact hceil

/-- For N=37399, the larger-factor promise alone supplies the lower bound
used by the verified residue computation. -/
theorem certificate_37399_of_larger_factor_le_255 {y t : ℕ}
    (heq : y^2=37399+t^2) (hupper : y+t≤255) :
    t=51 ∧ y=200 ∧ y+t=251 ∧ y-t=149 ∧
      Nat.sqrt 37399+2*t=295 := by
  apply PNRecovery.BoundedEstimates.unique_37399 heq
  exact smaller_factor_lower_bound (by decide) heq hupper (by decide)

/-- The two surviving residues and the radius are certified under the
explicit upper bound on the larger factor. -/
theorem certificate_32743_of_larger_factor_le_255 {y t : ℕ}
    (heq : y^2=32743+t^2) (hupper : y+t≤255) :
    (t=9 ∨ t=51) ∧ |(240 : ℤ)-(180+2*(t : ℤ))|≤42 := by
  apply PNRecovery.BoundedEstimates.certificate_32743 heq
  exact smaller_factor_lower_bound (by decide) heq hupper (by decide)

theorem certificate_36391_of_larger_factor_le_255 {y t : ℕ}
    (heq : y^2=36391+t^2) (hupper : y+t≤255) :
    (t=33 ∨ t=45) ∧ |(268 : ℤ)-(190+2*(t : ℤ))|≤12 := by
  apply PNRecovery.BoundedEstimates.certificate_36391 heq
  exact smaller_factor_lower_bound (by decide) heq hupper (by decide)

/-- When the positive hyperbola point has two prime factors, its half-gap
expression is the actual PN endpoint. Distinctness is supplied as t>0. -/
theorem endpoint_of_prime_hyperbola_point {N y t : ℕ}
    (hN : 0<N) (heq : y^2=N+t^2) (ht : 0<t)
    (hp : (y+t).Prime) (hq : (y-t).Prime) :
    PNRecovery.Endpoint.endpoint N=Nat.sqrt N+2*t := by
  obtain ⟨hty,hprod⟩ := natural_factorization hN heq
  have hqp : y-t<y+t := by omega
  have h := PNRecovery.Endpoint.endpoint_eq_sqrt_add_gap hp hq hqp
  rw [hprod] at h
  have hgap : (y+t)-(y-t)=2*t := by omega
  simpa only [hgap] using h

end PNRecovery.FactorPromises
