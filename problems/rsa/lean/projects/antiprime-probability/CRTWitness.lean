import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! Arbitrarily large obstruction primes in four independent sign classes. -/
namespace Antiprime.CRTWitness
open scoped Function

/-- Every finite system of pairwise coprime positive moduli and primitive local
residues has prime solutions beyond every prescribed cutoff. -/
theorem prime_in_crt_classes {ι : Type*} (S : Finset ι) (m r : ι → ℕ)
    (nonzero : ∀ i ∈ S, m i ≠ 0)
    (pair : Set.Pairwise S (Nat.Coprime on m))
    (primitive : ∀ i ∈ S, (r i).Coprime (m i)) (cut : ℕ) :
    ∃ x > cut, x.Prime ∧ ∀ i ∈ S, x ≡ r i [MOD m i] := by
  let M := ∏ i ∈ S, m i
  let z := Nat.chineseRemainderOfFinset r m S nonzero pair
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have hz : z.val.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact (z.property i hi).gcd_eq.trans (primitive i hi)
  obtain ⟨x,hx,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq cut hM hz
  refine ⟨x,hx,hp,fun i hi => ?_⟩
  exact (hr.of_dvd (Finset.dvd_prod_of_mem m hi)).trans (z.property i hi)

private theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h : 3<p) : p.Coprime 6 := by
  change p.Coprime (2*3)
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr (by omega),
     (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)⟩

/-- Four distinct primes above 3 specify private divisors for both sign choices;
r 0,r 1 are assigned to the first prime and r 2,r 3 to the second. -/
theorem four_sign_classes (r : Fin 4 → ℕ) (inj : Function.Injective r)
    (pr : ∀ i, (r i).Prime) (large : ∀ i, 3 < r i) (cut : ℕ) :
    ∃ p q : ℕ, cut < p ∧ p+2 < q ∧ Nat.Prime p ∧ Nat.Prime q ∧
    p ≡ 1 [MOD 6] ∧ q ≡ 1 [MOD 6] ∧
    p ≡ 1 [MOD r 0] ∧ p ≡ r 1 - 1 [MOD r 1] ∧
    p ≡ 2 [MOD r 2] ∧ p ≡ 2 [MOD r 3] ∧
    q ≡ 2 [MOD r 0] ∧ q ≡ 2 [MOD r 1] ∧
    q ≡ 1 [MOD r 2] ∧ q ≡ r 3 - 1 [MOD r 3] := by
  let m : Fin 5 → ℕ := Fin.cases 6 r
  let x : Fin 5 → ℕ := Fin.cases 1 (fun i => if i=0 then 1 else if i=1 then r i-1 else 2)
  let y : Fin 5 → ℕ := Fin.cases 1 (fun i => if i=2 then 1 else if i=3 then r i-1 else 2)
  have m0 : ∀ i ∈ Finset.univ, m i ≠ 0 := by
    intro i _
    cases i using Fin.cases with
    | zero => exact (by decide : (6:ℕ) ≠ 0)
    | succ i => exact (pr i).ne_zero
  have mc : Set.Pairwise (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) (Nat.Coprime on m) := by
    intro i _ j _ hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact (prime_coprime_six (pr j) (large j)).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact prime_coprime_six (pr i) (large i)
      | succ j => exact (Nat.coprime_primes (pr i) (pr j)).mpr (fun h =>
          hij (congrArg Fin.succ (inj h)))
  have small_cop (i : Fin 4) (c : ℕ) (hc : c = 1 ∨ c = r i-1 ∨ c = 2) :
      c.Coprime (r i) := by
    have h := large i
    apply Nat.Coprime.symm
    apply Nat.coprime_of_lt_minFac (by omega)
    rw [(pr i).minFac_eq]
    omega
  have xc : ∀ i ∈ Finset.univ, (x i).Coprime (m i) := by
    intro i _
    cases i using Fin.cases with
    | zero => exact Nat.coprime_one_left _
    | succ i =>
      apply small_cop i
      simp only [x,Fin.cases_succ]
      split_ifs <;> simp
  have yc : ∀ i ∈ Finset.univ, (y i).Coprime (m i) := by
    intro i _
    cases i using Fin.cases with
    | zero => exact Nat.coprime_one_left _
    | succ i =>
      apply small_cop i
      simp only [y,Fin.cases_succ]
      split_ifs <;> simp
  obtain ⟨p,hpc,hp,hx⟩ := prime_in_crt_classes _ m x m0 mc xc cut
  obtain ⟨q,hqc,hq,hy⟩ := prime_in_crt_classes _ m y m0 mc yc (p+2)
  exact ⟨p,q,hpc,hqc,hp,hq,hx 0 (by simp),hy 0 (by simp),
    hx 1 (by simp),hx 2 (by simp),hx 3 (by simp),hx 4 (by simp),
    hy 1 (by simp),hy 2 (by simp),hy 3 (by simp),hy 4 (by simp)⟩

end Antiprime.CRTWitness
