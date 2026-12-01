import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! A classification of arithmetic functions satisfying the two-power gcd identity.
The case r = s = 2 with weight p is Velin Yanev's formula (OEIS A063956).
Written proof and formalization of the classification: @DomTheDeveloper with Codex. -/

namespace GcdWeights
variable {G : Type*} [AddCommGroup G]

def Identity (r s : ℕ) (F : ℕ → G) : Prop :=
  ∀ m n, m ≠ 0 → n ≠ 0 →
    F (m*n) + F ((m^r).gcd n) + F (m.gcd (n^s)) = F m + F n

private def Local (r s : ℕ) (h : ℕ → G) : Prop :=
  ∀ i j, h (i+j) + h (min (i*r) j) + h (min i (j*s)) = h i + h j

/-- The three possible prime-power profiles. The value at exponent zero is zero. -/
def Profile (r s : ℕ) (h : ℕ → G) : Prop :=
  if r = 1 ∧ s = 1 then
    h 1 + h 1 = 0 ∧ ∀ k, h k = k • h 1
  else if r = 1 ∨ s = 1 then ∀ k, h k = 0
  else ∀ k, h k = if k = 1 then h 1 else 0

private theorem swap_local {r s : ℕ} {h : ℕ → G} (L : Local r s h) : Local s r h := by
  intro i j
  simpa only [min_comm, add_comm, add_left_comm, add_assoc] using L j i

private theorem at_one {r s : ℕ} {h : ℕ → G} (L : Local r s h) (hs : 0 < s)
    {k : ℕ} (hk : 0 < k) : h (k+1) + h (min r k) = h k := by
  have ht : 1 ≤ k*s := Nat.mul_pos hk hs
  have E := L 1 k
  rw [one_mul, min_eq_left ht, Nat.add_comm 1 k, add_comm (h 1) (h k)] at E
  exact add_right_cancel E

private theorem large_power {r s : ℕ} {h : ℕ → G} (L : Local r s h)
    (hr : 2 ≤ r) (hs : 0 < s) : ∀ k, 2 ≤ k → h k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have E := at_one L hs (k := j) (by omega)
    by_cases hj : j = 1
    · subst j
      simpa [min_eq_right (by omega : 1 ≤ r)] using E
    · rw [ih j (by omega) (by omega),
          ih (min r j) (by omega) (by omega), add_zero] at E
      exact E

private theorem mixed {s : ℕ} {h : ℕ → G} (L : Local 1 s h) (hs : 2 ≤ s)
    (hz : h 0 = 0) : ∀ k, h k = 0 := by
  have H := large_power (swap_local L) hs (by decide)
  have E := at_one L (by omega) (k := 2) (by decide)
  have hone : h 1 = 0 := by simpa [H 3 (by decide), H 2 (by decide)] using E
  intro k
  rcases k with _ | _ | k
  · exact hz
  · exact hone
  · exact H _ (by omega)

private theorem local_iff {r s : ℕ} {h : ℕ → G} (hr : 0 < r) (hs : 0 < s)
    (hz : h 0 = 0) : Local r s h ↔ Profile r s h := by
  by_cases hr1 : r = 1 <;> by_cases hs1 : s = 1
  · subst r; subst s
    simp only [Profile, and_self, ite_true]
    constructor
    · intro L
      have step (k : ℕ) (hk : 0 < k) : h (k+1) + h 1 = h k := by
        simpa [min_eq_left (show 1 ≤ k by omega)] using at_one L (by decide) hk
      have h2 : h 2 = 0 := by simpa using step 1 (by decide)
      have h4 : h 4 = 0 := by simpa [h2] using L 2 2
      have h3 : h 1 = h 3 := by simpa [h4] using step 3 (by decide)
      have torsion : h 1 + h 1 = 0 := by simpa [← h3, h2] using step 2 (by decide)
      refine ⟨torsion, ?_⟩
      intro k
      induction k with
      | zero => simpa using hz
      | succ k ih =>
        by_cases hk : k = 0
        · simp [hk]
        · apply add_right_cancel (b := h 1)
          rw [step k (Nat.pos_of_ne_zero hk), succ_nsmul, add_assoc, torsion, add_zero, ih]
    · rintro ⟨T,H⟩ i j
      have kill (k : ℕ) : k • h 1 + k • h 1 = 0 := by rw [← nsmul_add, T, nsmul_zero]
      simp only [mul_one, H (i+j), H i, H j, H (min i j), add_nsmul, add_assoc]
      rw [← add_assoc (j • h 1), add_assoc (j • h 1), kill, add_zero]
  · subst r
    simpa [Profile, hs1] using
      (show Local 1 s h ↔ ∀ k, h k = 0 from ⟨fun L => mixed L (by omega) hz,
        fun H i j => by simp [H]⟩)
  · subst s
    simpa [Profile, hr1] using
      (show Local r 1 h ↔ ∀ k, h k = 0 from ⟨fun L => mixed (swap_local L) (by omega) hz,
        fun H i j => by simp [H]⟩)
  · simp only [Profile, hr1, hs1, or_self, and_self, ite_false]
    constructor
    · intro L k
      split_ifs with hk
      · rw [hk]
      · by_cases h0 : k = 0
        · simpa [h0] using hz
        · exact large_power L (by omega) hs k (by omega)
    · intro H i j
      by_cases hi : i = 0
      · simp [hi, hz]
      by_cases hj : j = 0
      · simp [hj, hz]
      have hsum : i+j ≠ 1 := by omega
      have hir : 2 ≤ i*r := by simpa using Nat.mul_le_mul (by omega : 1 ≤ i) (by omega : 2 ≤ r)
      have hjs : 2 ≤ j*s := by simpa using Nat.mul_le_mul (by omega : 1 ≤ j) (by omega : 2 ≤ s)
      have hleft : min (i*r) j = 1 ↔ j = 1 := by omega
      have hright : min i (j*s) = 1 ↔ i = 1 := by omega
      simpa only [H (i+j), H (min (i*r) j), H (min i (j*s)), H i, H j, hleft, hright,
        ite_eq_right hsum, zero_add] using (add_comm (if j = 1 then h 1 else 0) (if i = 1 then h 1 else 0))

/-- Sum over the prime-power components of n. -/
def componentSum (W : ℕ → ℕ → G) (n : ℕ) : G :=
  ∑ p ∈ n.primeFactors, W p (n.factorization p)

private theorem sum_identity {r s : ℕ} {W : ℕ → ℕ → G}
    (zero : ∀ p, W p 0 = 0) (loc : ∀ p, p.Prime → Local r s (W p)) :
    Identity r s (componentSum W) := by
  intro m n hm hn
  let S := (m*n).primeFactors
  have extendTo (t : ℕ) (ht : t ∣ m*n) :
      componentSum W t = ∑ p ∈ S, W p (t.factorization p) := by
    apply Finset.sum_subset (Nat.primeFactors_mono ht (Nat.mul_ne_zero hm hn))
    intro p _ h
    have hz : t.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by simpa only [Nat.support_factorization] using h)
    simp [hz, zero]
  have hmd : m ∣ m*n := dvd_mul_right _ _
  have hnd : n ∣ m*n := dvd_mul_left _ _
  rw [extendTo _ (dvd_refl _), extendTo _ ((Nat.gcd_dvd_right _ _).trans hnd),
    extendTo _ ((Nat.gcd_dvd_left _ _).trans hmd), extendTo _ hmd, extendTo _ hnd]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simpa only [Nat.factorization_mul hm hn, Finsupp.add_apply,
    Nat.factorization_gcd (pow_ne_zero r hm) hn, Nat.factorization_gcd hm (pow_ne_zero s hn),
    Nat.factorization_pow, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul, Nat.mul_comm]
    using loc p (Nat.prime_of_mem_primeFactors hp) (m.factorization p) (n.factorization p)

private theorem gcd_powers (p i j : ℕ) :
    (p^i).gcd (p^j) = p ^ min i j := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, Nat.gcd_eq_left (pow_dvd_pow p hij)]
  · rw [min_eq_right hji, Nat.gcd_eq_right (pow_dvd_pow p hji)]

private theorem identity_one {r s : ℕ} {F : ℕ → G} (H : Identity r s F) : F 1 = 0 := by
  simpa using H 1 1 one_ne_zero one_ne_zero

private theorem coprime_add {r s : ℕ} {F : ℕ → G} (H : Identity r s F) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) : F (a*b) = F a + F b := by
  simpa [(hab.pow_left r).gcd_eq_one, (hab.pow_right s).gcd_eq_one, identity_one H] using
    H a b ha hb

/-- All solutions on positive integers, including asymmetric powers and the 2-torsion case.
The function's value at zero is unrestricted. -/
theorem classification {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (F : ℕ → G) :
    Identity r s F ↔ ∃ W : ℕ → ℕ → G, (∀ p, W p 0 = 0) ∧
      (∀ p, p.Prime → Profile r s (W p)) ∧
      ∀ n, n ≠ 0 → F n = componentSum W n := by
  constructor
  · intro H
    let W (p k : ℕ) := F (p^k)
    have zero (p : ℕ) : W p 0 = 0 := by simp [W, identity_one H]
    have localLaw (p : ℕ) (hp : p.Prime) : Local r s (W p) := by
      intro i j
      simpa only [W, pow_add, ← pow_mul, gcd_powers] using
        H (p^i) (p^j) (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
    have Hsum := sum_identity zero localLaw
    refine ⟨W, zero, fun p hp => (local_iff hr hs (zero p)).mp (localLaw p hp), ?_⟩
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk _
      simp [componentSum, Nat.primeFactors_prime_pow hk.ne' hp, hp.factorization_pow,
        W]
    · simp
    · simp [componentSum, identity_one H]
    · intro a b ha hb hab iha ihb _
      have na : a ≠ 0 := by omega
      have nb : b ≠ 0 := by omega
      rw [coprime_add H na nb hab, coprime_add Hsum na nb hab, iha na, ihb nb]
  · rintro ⟨W, zero, prof, agree⟩ m n hm hn
    have H := sum_identity zero (fun p hp => (local_iff hr hs (zero p)).mpr (prof p hp))
    rw [agree _ (mul_ne_zero hm hn), agree _ (by exact Nat.gcd_ne_zero_right hn),
      agree _ (by exact Nat.gcd_ne_zero_left hm), agree _ hm, agree _ hn]
    exact H m n hm hn

end GcdWeights

#print axioms GcdWeights.classification
