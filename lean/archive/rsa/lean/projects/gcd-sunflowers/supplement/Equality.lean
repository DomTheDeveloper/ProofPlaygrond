import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree

/-! Equality in the mixed-rank equal-LCM bound. -/
namespace SunflowerEquality
open Finset ArithmeticFunction
open scoped Omega

private theorem prod_divides (D : Finset ℕ) (M : ℕ)
    (hd : ∀ d ∈ D, d ∣ M) (hc : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.Coprime b) :
    (∏ d ∈ D, d) ∣ M := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [prod_insert hx]
    have subset : T ⊆ insert x T := subset_insert _ _
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd _ (mem_insert_self ..))
      (ih (fun n hn => hd n (subset hn)) (fun a ha b hb => hc a (subset ha) b (subset hb)))
    exact Nat.coprime_prod_right_iff.mpr fun y hy =>
      hc _ (mem_insert_self ..) _ (subset hy) (fun e => hx (e ▸ hy))

private theorem omega_prod (D : Finset ℕ) (hz : ∀ d ∈ D, d ≠ 0) :
    Ω (∏ d ∈ D, d) = ∑ d ∈ D, Ω d := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hT : ∀ d ∈ T, d ≠ 0 := fun d hd => hz d (mem_insert_of_mem hd)
    rw [prod_insert hx, sum_insert hx, cardFactors_mul (hz _ (mem_insert_self ..))
      (prod_ne_zero_iff.mpr hT), ih hT]

/-- At equality the complementary divisors are distinct primes, with a possible unit. -/
theorem quotient_classification {D : Finset ℕ} {M k : ℕ} (hk : 0 < k) (hM : M ≠ 0)
    (hc : D.card = k+1) (hd : ∀ d ∈ D, d ∣ M)
    (hcop : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.Coprime b)
    (hr : ∀ d ∈ D, Ω (M/d) ≤ k) :
    M = ∏ d ∈ D, d ∧ ∀ d ∈ D, d = 1 ∨ d.Prime := by
  obtain ⟨w, hw⟩ := prod_divides D M hd hcop
  have hw0 : w ≠ 0 := fun h => hM (by simpa [h] using hw)
  have pos (d) (h : d ∈ D) : 0 < d :=
    Nat.pos_of_dvd_of_pos (hd d h) (Nat.pos_of_ne_zero hM)
  have pivot (a) (ha : a ∈ D) (good : ∀ d ∈ D.erase a, d ≠ 1) :
      w = 1 ∧ ∀ d ∈ D.erase a, d.Prime := by
    let T := D.erase a
    have cnt : T.card = k := by simp [T, card_erase_of_mem ha, hc]
    have nz : ∀ d ∈ T, d ≠ 0 := fun d h => (pos d (mem_of_mem_erase h)).ne'
    have hdiv : M/a = (∏ d ∈ T, d)*w := by
      rw [hw, ← prod_erase_mul D (fun x : ℕ => x) ha]
      rw [mul_right_comm _ a w, Nat.mul_div_cancel _ (pos a ha)]
    have cap := hr a ha
    rw [hdiv, cardFactors_mul (prod_ne_zero_iff.mpr nz) hw0, omega_prod T nz] at cap
    have lower : ∀ d ∈ T, 1 ≤ Ω d := fun d h =>
      cardFactors_pos_iff_one_lt.mpr (by have := nz d h; have := good d h; omega)
    have sum1 : (∑ _d ∈ T, (1:ℕ)) = k := by simp [cnt]
    have ge := Finset.sum_le_sum lower
    have equal : (∑ _d ∈ T, (1:ℕ)) = ∑ d ∈ T, Ω d := by omega
    exact ⟨((cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega : Ω w = 0)).resolve_left hw0),
      fun d h => cardFactors_eq_one_iff_prime.mp (((sum_eq_sum_iff_of_le lower).mp equal d h).symm)⟩
  have exists_pivot (d : ℕ) (h : d ≠ 1) : ∃ a ∈ D, a ≠ d ∧ ∀ e ∈ D.erase a, e ≠ 1 := by
    by_cases one : 1 ∈ D
    · exact ⟨1,one,h.symm,fun _ he => ne_of_mem_erase he⟩
    · obtain ⟨a,ha,hne⟩ := D.exists_mem_ne (by omega) d
      exact ⟨a,ha,hne,fun e he h1 => one (h1 ▸ mem_of_mem_erase he)⟩
  obtain ⟨a,ha,_,hg⟩ := exists_pivot 0 (by decide)
  refine ⟨by simpa [(pivot a ha hg).1] using hw, ?_⟩
  intro d hd'
  by_cases h : d = 1
  · exact Or.inl h
  obtain ⟨b,hb,hbd,good⟩ := exists_pivot d h
  exact Or.inr ((pivot b hb good).2 d (mem_erase.mpr ⟨hbd.symm,hd'⟩))

/-- With k+1 distinct entries, the tuple consists of M/p for each prime
of a squarefree M, optionally together with M itself. -/
theorem equality_classification {A : Finset ℕ} {M k : ℕ} (hk : 0 < k)
    (hc : A.card = k+1) (hr : ∀ a ∈ A, 0 < a ∧ Ω a ≤ k)
    (hl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.lcm b = M) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ M = (∏ p ∈ P, p) ∧ Squarefree M ∧
      ((P.card = k+1 ∧ A = P.image (M / ·)) ∨
        (P.card = k ∧ A = insert M (P.image (M / ·)))) := by
  classical
  have partner (a : ℕ) := A.exists_mem_ne (by omega : 1 < A.card) a
  have hd a (ha : a ∈ A) : a ∣ M := by
    obtain ⟨b,hb,hne⟩ := partner a
    rw [← hl a ha b hb hne.symm]
    exact Nat.dvd_lcm_left .. 
  obtain ⟨a,ha,_⟩ := partner 0
  obtain ⟨b,hb,ne⟩ := partner a
  have hM : M ≠ 0 := by
    rw [← hl a ha b hb ne.symm]
    exact Nat.lcm_ne_zero (hr a ha).1.ne' (hr b hb).1.ne'
  let D := A.image (M / ·)
  have inv (x) (hx : x ∈ A) := Nat.div_div_self (hd x hx) hM
  have hD : D.card = k+1 := (Finset.card_image_of_injOn (fun x hx y hy e => by
    simpa only [inv x hx, inv y hy] using congrArg (M / ·) e)).trans hc
  have back : D.image (M / ·) = A := by
    ext x
    simp only [D, mem_image]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa [inv y hy] using hy
    · exact fun hx => ⟨M/x,⟨x,hx,rfl⟩,inv x hx⟩
  have divides : ∀ d ∈ D, d ∣ M := by
    rintro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Nat.div_dvd_of_dvd (hd x hx)
  have cop : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → u.Coprime v := by
    intro u hu v hv h
    have eq := Nat.div_lcm_eq_div_gcd (divides u hu) (divides v hv)
    have member (d) (h : d ∈ D) : M/d ∈ A := back ▸ mem_image_of_mem _ h
    have neq : M/u ≠ M/v := fun e => h (by
      simpa only [Nat.div_div_self (divides u hu) hM, Nat.div_div_self (divides v hv) hM]
        using congrArg (M / ·) e)
    rw [hl _ (member _ hu) _ (member _ hv) neq] at eq
    exact (Nat.div_eq_self.mp eq.symm).resolve_left hM
  have cap : ∀ d ∈ D, Ω (M/d) ≤ k := fun d h => (hr _ (back ▸ mem_image_of_mem _ h)).2
  obtain ⟨mass,form⟩ := quotient_classification hk hM hD divides cop cap
  let P := D.erase 1
  have primes : ∀ p ∈ P, Nat.Prime p := fun p h => (form p (mem_of_mem_erase h)).resolve_left (ne_of_mem_erase h)
  have prodEq : M = ∏ p ∈ P, p := by
    by_cases one : 1 ∈ D
    · simpa [P] using mass.trans (prod_erase_mul D id one).symm
    · simpa [P,erase_eq_of_notMem one] using mass
  refine ⟨P,primes,prodEq,?_,?_⟩
  · rw [prodEq]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · exact fun x hx y hy hn => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes x hx) (primes y hy)).2 hn)
    · exact fun p h => (primes p h).squarefree
  · by_cases one : 1 ∈ D
    · right
      refine ⟨by simp [P,card_erase_of_mem one,hD],?_⟩
      have eq : insert 1 P = D := insert_erase one
      calc
        A = D.image (M / ·) := back.symm
        _ = (insert 1 P).image (M / ·) := congrArg _ eq.symm
        _ = _ := by simp
    · left
      simpa only [P,erase_eq_of_notMem one] using And.intro hD back.symm

/-- At exact positive rank only the prime-deletion alternative remains. -/
theorem exact_equality {A : Finset ℕ} {M k : ℕ} (hk : 0 < k)
    (hc : A.card = k+1) (hr : ∀ a ∈ A, 0 < a ∧ Ω a = k)
    (hl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.lcm b = M) :
    ∃ P : Finset ℕ, P.card = k+1 ∧ (∀ p ∈ P, p.Prime) ∧
      M = (∏ p ∈ P, p) ∧ Squarefree M ∧ A = P.image (M / ·) := by
  obtain ⟨P,hp,prod,sq,case₁ | case₂⟩ := equality_classification hk hc
    (fun a ha => ⟨(hr a ha).1,(hr a ha).2.le⟩) hl
  · exact ⟨P,case₁.1,hp,prod,sq,case₁.2⟩
  · obtain ⟨p,hm⟩ := Finset.card_pos.mp (by rw [case₂.1]; exact hk : 0 < P.card)
    have hM : M ∈ A := case₂.2 ▸ mem_insert_self ..
    have hn : M/p ∈ A := case₂.2 ▸ mem_insert_of_mem (mem_image_of_mem _ hm)
    have divides : p ∣ M := prod ▸ Finset.dvd_prod_of_mem (fun x : ℕ => x) hm
    have e := congrArg (fun x : ℕ => Ω x) (Nat.div_mul_cancel divides)
    rw [cardFactors_mul (hr _ hn).1.ne' (hp _ hm).ne_zero, (hr _ hn).2,
      cardFactors_apply_prime (hp _ hm), (hr _ hM).2] at e
    omega

end SunflowerEquality
