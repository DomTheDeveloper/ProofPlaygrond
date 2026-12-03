import ExponentSieve
import Mathlib.Data.Nat.Factorization.Defs

/-! An exact arithmetic interpretation of the exponent test box. -/
namespace Antiprime.ExponentSieve

abbrev PrimeIndex (M : ℕ) := {p : ℕ // p ∈ M.primeFactors}
abbrev DivisorBox (M : ℕ) := Box (fun p : PrimeIndex M => M.factorization p.val)

/-- The vector of valuations of a divisor of positive M. -/
def valuations {M d : ℕ} (hM : M ≠ 0) (hd : d ∣ M) : DivisorBox M := fun p =>
  ⟨d.factorization p.val, Nat.lt_succ_of_le
    ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hM hd) hM).2 hd p.val)⟩

/-- Any exponent E, including zero, induces the test at gcd(M,E). -/
theorem divisor_test {M d E : ℕ} (hM : M ≠ 0) (hd : d ∣ M) :
    d ∣ E ↔ accepts (valuations hM hd) (valuations hM (Nat.gcd_dvd_left M E)) := by
  have d0 := ne_zero_of_dvd_ne_zero hM hd
  have g0 := ne_zero_of_dvd_ne_zero hM (Nat.gcd_dvd_left M E)
  constructor
  · intro h p
    exact (Nat.factorization_le_iff_dvd d0 g0).2 (Nat.dvd_gcd hd h) p.val
  · intro h
    have dg : d ∣ M.gcd E := by
      apply (Nat.factorization_le_iff_dvd d0 g0).1
      intro p
      by_cases hp : p ∈ M.primeFactors
      · exact h ⟨p,hp⟩
      · have hzero : M.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hp
        have le := (Nat.factorization_le_iff_dvd d0 hM).2 hd p
        rw [hzero] at le
        exact le.trans (Nat.zero_le _)
    exact dg.trans (Nat.gcd_dvd_right M E)

private noncomputable def exponents {M : ℕ} (v : DivisorBox M) : ℕ →₀ ℕ :=
  Finsupp.onFinset M.primeFactors (fun p => if h : p ∈ M.primeFactors then (v ⟨p,h⟩).val else 0)
    (by intro p h; by_contra no; simp [no] at h)

private theorem exponents_le {M : ℕ} (v : DivisorBox M) : exponents v ≤ M.factorization := by
  intro p
  by_cases h : p ∈ M.primeFactors
  · simpa only [exponents, Finsupp.onFinset_apply, dite_eq_left h] using Nat.lt_succ_iff.mp (v ⟨p,h⟩).isLt
  · simp only [exponents, Finsupp.onFinset_apply, dite_eq_right h, Nat.zero_le]

/-- Every box threshold is realized by an integer exponent dividing M. -/
theorem every_vector_realized {M : ℕ} (hM : M ≠ 0) (v : DivisorBox M) :
    ∃ E : ℕ, ∃ hd : E ∣ M, valuations hM hd = v := by
  let E := (exponents v).prod (· ^ ·)
  have hd : E ∣ M := Nat.prod_pow_dvd_of_le_factorization (exponents_le v)
  refine ⟨E,hd,?_⟩
  funext p
  apply Fin.ext
  change E.factorization p.val = (v p).val
  have hf : E.factorization = exponents v :=
    Nat.factorization_prod_pow_eq_self_of_le_factorization (exponents_le v)
  rw [hf]
  simp only [exponents, Finsupp.onFinset_apply, dite_eq_left p.property]

/-- An arbitrary exponent has the unique normalized divisor signature determined by its gcd. -/
def normalized {M : ℕ} (hM : M ≠ 0) (E : ℕ) : DivisorBox M :=
  valuations hM (Nat.gcd_dvd_left M E)

private theorem vector_injective {M d e : ℕ} {hM : M ≠ 0} {hd : d ∣ M} {he : e ∣ M}
    (agree : valuations hM hd = valuations hM he) : d = e := by
  have dg : ∀ p ∉ M.primeFactors, d.factorization p = 0 ∧ e.factorization p = 0 := by
    intro p hp
    have zero : M.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    have ld := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hM hd) hM).2 hd p
    have le := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hM he) hM).2 he p
    omega
  apply Nat.eq_of_factorization_eq (ne_zero_of_dvd_ne_zero hM hd) (ne_zero_of_dvd_ne_zero hM he)
  intro p
  by_cases hp : p ∈ M.primeFactors
  · exact congrArg (fun (v : DivisorBox M) => (v ⟨p,hp⟩).val) agree
  · exact (dg p hp).1.trans (dg p hp).2.symm

/-- A concrete collection of integer divisibility queries identifies every divisor of M
exactly when its gcd-normalizations contain every mandatory cap. -/
theorem all_exponent_tests {M : ℕ} (hM : M ≠ 0) (S : Finset ℕ) :
    (∀ d e : ℕ, d ∣ M → e ∣ M → (∀ E ∈ S, (d ∣ E ↔ e ∣ E)) → d = e) ↔
    canonical (fun p : PrimeIndex M => M.factorization p.val) ⊆ S.image (normalized hM) := by
  classical
  rw [canonical_subset_iff]
  constructor
  · intro raw x y agree
    obtain ⟨d,hd,rfl⟩ := every_vector_realized hM x
    obtain ⟨e,he,rfl⟩ := every_vector_realized hM y
    have de := raw d e hd he (by
      intro E hE
      rw [divisor_test hM hd, divisor_test hM he]
      exact agree _ (Finset.mem_image_of_mem _ hE))
    subst e
    rfl
  · intro boxSep d e hd he agree
    apply vector_injective (hM := hM) (hd := hd) (he := he)
    apply boxSep
    intro t ht
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp ht
    exact (divisor_test hM hd).symm.trans ((agree E hE).trans (divisor_test hM he))

end Antiprime.ExponentSieve
