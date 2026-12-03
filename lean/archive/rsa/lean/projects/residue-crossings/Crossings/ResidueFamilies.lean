module

public import Crossings.ResidueCollision

/-!
# Fixed families of residue observations

Any fixed finite family of positive moduli has a positive common multiple.
It follows that even arbitrarily elaborate postprocessing of that fixed residue
vector cannot decide sum-of-two-squares representability on all distinct odd
semiprimes. This statement does not cover moduli chosen as a function of N.
-/

@[expose] public section

namespace Crossings

/-- Agreement modulo M implies agreement modulo every divisor of M. -/
theorem residue_vector_equal_of_common_multiple {I : Type*} (moduli : I → ℕ)
    {M a b : ℕ} (hdiv : ∀ i, moduli i ∣ M) (h : a % M = b % M) :
    (fun i => a % moduli i) = (fun i => b % moduli i) := by
  funext i
  have hh := congrArg (fun x => x % moduli i) h
  simpa only [Nat.mod_mod_of_dvd _ (hdiv i)] using hh

/-- No fixed residue vector with a positive common modulus gives a universal
decision procedure, even with an arbitrary decoder. -/
theorem no_fixed_residue_vector_classifier {I : Type*} (moduli : I → ℕ)
    {M : ℕ} (hM : 0 < M) (hdiv : ∀ i, moduli i ∣ M) :
    ¬ ∃ classifier : (I → ℕ) → Prop,
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 →
        (classifier (fun i => (p * q) % moduli i) ↔ SumTwoSquares (p * q)) := by
  rintro ⟨classifier, hc⟩
  obtain ⟨p, q, r, s, hbp, hpq, hbr, hrs, hp, hq, hr, hs,
    hp4, hq4, hr4, hs4, heq, hyes, hno⟩ := fixed_modulus_semiprime_collision M 2 hM
  have hvec := residue_vector_equal_of_common_multiple moduli hdiv heq
  have hpos := (hc p q hp hq (by omega) (by omega) (by omega)).mpr hyes
  rw [hvec] at hpos
  exact hno ((hc r s hr hs (by omega) (by omega) (by omega)).mp hpos)

/-- Concrete finite-family formulation: the product is a common multiple. -/
theorem no_finite_residue_classifier {I : Type*} [Fintype I] (moduli : I → ℕ)
    (hpos : ∀ i, 0 < moduli i) :
    ¬ ∃ classifier : (I → ℕ) → Prop,
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 →
        (classifier (fun i => (p * q) % moduli i) ↔ SumTwoSquares (p * q)) := by
  classical
  apply no_fixed_residue_vector_classifier moduli
    (M := ∏ i, moduli i)
    (Finset.prod_pos fun i _ => hpos i)
  intro i
  exact Finset.dvd_prod_of_mem moduli (Finset.mem_univ i)

end Crossings
