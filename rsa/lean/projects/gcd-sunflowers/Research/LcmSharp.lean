module

public import Research.LcmRank

@[expose] public section
namespace SunflowerResearch
open Finset ArithmeticFunction
open scoped Omega

/-- Omit one prime at a time from a product of k+1 different primes. -/
theorem sharp_equal_lcm (k : ℕ) : ∃ A : Finset ℕ, A.card = k+1 ∧
    (∀ a ∈ A, Squarefree a ∧ Ω a = k) ∧ Erdos856.HasEqualLcmTuple (k+1) A := by
  classical
  let lab := GcdBlocks.primeLabel (Fin (k+1))
  have hp (i : Fin (k+1)) : (lab i).Prime := GcdBlocks.primeLabel_prime i
  let P := ∏ i, lab i
  have hsq : Squarefree P := by
    simpa [P, GcdBlocks.primeValue] using GcdBlocks.value_squarefree lab hp univ
  have hd (i : Fin (k+1)) : lab i ∣ P := Finset.dvd_prod_of_mem lab (mem_univ i)
  have omega_prod (T : Finset (Fin (k+1))) : Ω (∏ i ∈ T, lab i) = T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have h0 : (∏ j ∈ T, lab j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (hp j).ne_zero)
      rw [Finset.prod_insert hi, cardFactors_mul (hp i).ne_zero h0, cardFactors_apply_prime (hp i),
        ih, Finset.card_insert_of_notMem hi, Nat.add_comm]
  have hP : Ω P = k+1 := by simpa [P] using omega_prod univ
  let v (i : Fin (k+1)) := P / lab i
  have hinj : Function.Injective v := by
    intro i j he
    apply lab.injective
    simpa only [v, Nat.div_div_self (hd i) hsq.ne_zero, Nat.div_div_self (hd j) hsq.ne_zero]
      using congrArg (P / ·) he
  let A := univ.image v
  have hc : A.card = k+1 := by simp [A, Finset.card_image_of_injective _ hinj]
  refine ⟨A,hc,?_,A,Subset.rfl,hc,P,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have hs : Squarefree (v i) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (hd i))
    refine ⟨hs,?_⟩
    have h := congrArg (fun x : ℕ => Ω x) (Nat.div_mul_cancel (hd i))
    change Ω (v i * lab i) = Ω P at h
    rw [cardFactors_mul hs.ne_zero (hp i).ne_zero, cardFactors_apply_prime (hp i), hP] at h
    omega
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have ne : lab i ≠ lab j := fun h => hab (congrArg v (lab.injective h))
    have hg : (lab i).gcd (lab j) = 1 := (Nat.coprime_primes (hp i) (hp j)).mpr ne
    simpa [v, hg] using Nat.div_lcm_eq_div_gcd (hd i) (hd j)

end SunflowerResearch
