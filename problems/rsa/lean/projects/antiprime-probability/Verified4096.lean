import CertifiedWitness
import Pocklington
import WitnessResidues

/-! Primality of the six integers used in the explicit semiprime obstruction
and the resulting probability bound for all signed local orders. -/

namespace Antiprime.CertifiedWitness

set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

private def Row (n f a : ℕ) : Prop :=
  a ^ (n - 1) % n = 1 ∧ (a ^ ((n - 1) / f) % n + n - 1).Coprime n

private theorem one_factor {n f a k : ℕ} (hn : 1 < n) (hf : f.Prime)
    (hdiv : f ^ (k + 1) ∣ n - 1) (hsize : n < (f ^ (k + 1)) ^ 2)
    (hrow : Row n f a) : n.Prime := by
  apply Pocklington.prime_of_large_common_factor hn hsize
  exact fun _ hr hrn => Pocklington.witness hn hf hdiv hrow.1 hrow.2 hr hrn

private theorem two_factors {n f a b k : ℕ} (hn : 1 < n) (hf : f.Prime)
    (htwo : 2 ^ (k + 1) ∣ n - 1) (hdiv : f ∣ n - 1)
    (hsize : n < (2 ^ (k + 1) * f)^2) (hcop : (2 ^ (k + 1)).Coprime f)
    (hrow2 : Row n 2 a) (hrowf : Row n f b) : n.Prime := by
  apply Pocklington.prime_of_large_common_factor hn hsize
  intro r hr hrn
  apply hcop.mul_dvd_of_dvd_of_dvd
  · exact Pocklington.witness hn Nat.prime_two htwo hrow2.1 hrow2.2 hr hrn
  · have hd : f ^ (0 + 1) ∣ n - 1 := by simpa using hdiv
    simpa using Pocklington.witness (k := 0) hn hf hd hrowf.1 hrowf.2 hr hrn

private theorem primes_of_rows (ra : Row A 2 3) (rb : Row B 2 3)
    (rc : Row C 2 5) (rd : Row D 2 7)
    (rp2 : Row p 2 5) (rpa : Row p A 2) (rq2 : Row q 2 11) (rqc : Row q C 2) :
    A.Prime ∧ B.Prime ∧ C.Prime ∧ D.Prime ∧ p.Prime ∧ q.Prime := by
  have ha := one_factor (k := 984) (by decide) Nat.prime_two (by decide) (by decide) ra
  have hb := one_factor (k := 984) (by decide) Nat.prime_two (by decide) (by decide) rb
  have hc := one_factor (k := 984) (by decide) Nat.prime_two (by decide) (by decide) rc
  have hd := one_factor (k := 984) (by decide) Nat.prime_two (by decide) (by decide) rd
  exact ⟨ha, hb, hc, hd,
    two_factors (k := 25) (by decide) ha (by decide) (by decide) (by decide) (by decide) rp2 rpa,
    two_factors (k := 25) (by decide) hc (by decide) (by decide) (by decide) (by decide) rq2 rqc⟩

/-- All four private divisors and both factors of the 4096-bit fixture are prime. -/
theorem fixture_primes : A.Prime ∧ B.Prime ∧ C.Prime ∧ D.Prime ∧ p.Prime ∧ q.Prime :=
  primes_of_rows ⟨A_two_full, A_two_short⟩ ⟨B_two_full, B_two_short⟩
    ⟨C_two_full, C_two_short⟩ ⟨D_two_full, D_two_short⟩
    ⟨p_two_full, p_two_short⟩ ⟨p_private_full, p_private_short⟩
    ⟨q_two_full, q_two_short⟩ ⟨q_private_full, q_private_short⟩

/-- The explicit 4096-bit semiprime obeys the probability ceiling for every
choice of local signs and every budget through 2^1000. -/
theorem verified_all_signs
    (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (hG : Nat.card G=localOrder p s) (hH : Nat.card H=localOrder q t)
    (L : ℕ) (hL : L≤cutoff) :
    let E := exponent s t
    let steps := PublicBounds.groupedSchedule L
    1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 (ordCompl[2] E) (E.factorization 2) steps} : ℚ) /
      Nat.card (G×H) < 1/(2:ℚ)^999 := by
  obtain ⟨ha, hb, hc, hd, _, _⟩ := fixture_primes
  exact actual_all_signs ha hb hc hd G H s t hs ht hG hH L hL

end Antiprime.CertifiedWitness
