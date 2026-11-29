module

public import Research.Rank
public import Research.TwentyWitness

/-! Twenty squarefree products of three primes from two disjoint ten-face systems. -/

@[expose] public section
namespace SunflowerResearch
open ArithmeticFunction
open scoped Omega

def twentyProducts : Finset ℕ := Finset.univ.image TwentyWitness.value

private theorem twenty_card : twentyProducts.card = 20 := by
  rw [twentyProducts, Finset.card_image_of_injective _ (fun _ _ h => TwentyWitness.values_distinct _ _ h)]
  exact Fintype.card_fin 20

private theorem prime_from_certificate {p : ℕ} (h : TwentyWitness.PrimeBelow p) : p.Prime :=
  Nat.prime_def_lt'.2 ⟨h.1, fun d hd hdp => h.2 ⟨d,hdp⟩ hd⟩

private theorem twenty_three_factors : ∀ n ∈ twentyProducts, Squarefree n ∧ Ω n = 3 := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨p,q,r,he⟩ : ∃ p q r, TwentyWitness.labels i = (p,q,r) :=
    ⟨_,_,_,rfl⟩
  have hc := TwentyWitness.factor_certificate i
  rw [he] at hc
  obtain ⟨hp',hq',hr',hlt,hgt,_⟩ := hc
  have hp := prime_from_certificate hp'
  have hq := prime_from_certificate hq'
  have hr := prime_from_certificate hr'
  have hpq := (Nat.coprime_primes hp hq).2 hlt.ne
  have hpr := (Nat.coprime_primes hp hr).2 (hlt.trans hgt).ne
  have hqr := (Nat.coprime_primes hq hr).2 hgt.ne
  have hv : TwentyWitness.value i = p*q*r := by simp [TwentyWitness.value, he]
  rw [hv]
  constructor
  · exact (Nat.squarefree_mul (hpr.mul_left hqr)).2
      ⟨(Nat.squarefree_mul hpq).2 ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  · rw [cardFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp, cardFactors_apply_prime hq,
      cardFactors_apply_prime hr]

private theorem twenty_free : ¬ GcdBlocks.HasGcdSubset 3 twentyProducts := by
  rintro ⟨a, hi, hm, d, h⟩
  have choice (i : Fin 3) : ∃ j, TwentyWitness.value j = a i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hm i)
    exact ⟨j, hj⟩
  choose j hj using choice
  have ji : Function.Injective j := fun i k he => hi
    ((hj i).symm.trans ((congrArg TwentyWitness.value he).trans (hj k)))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  apply TwentyWitness.no_equal_gcd_triple (j 0) (j 1) (j 2) (fun he => h01 (ji he))
    (fun he => h02 (ji he)) (fun he => h12 (ji he))
  simp only [hj]
  exact ⟨(h _ _ h01).trans (h _ _ h02).symm, (h _ _ h01).trans (h _ _ h12).symm⟩

theorem twenty_bounded : ∀ n ∈ twentyProducts, 1 ≤ n ∧ n ≤ 5365 := by
  have table : ∀ i : Fin 20, 1 ≤ TwentyWitness.value i ∧ TwentyWitness.value i ≤ 5365 := by decide
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact table i

theorem twenty_products_certificate :
    twentyProducts.card = 20 ∧ (∀ n ∈ twentyProducts, Squarefree n ∧ Ω n = 3) ∧
      ¬ GcdBlocks.HasGcdSubset 3 twentyProducts := ⟨twenty_card, twenty_three_factors, twenty_free⟩

theorem twenty_rank_three : FreeAtSquarefreeOmega 3 3 20 :=
  ⟨twentyProducts, twenty_card, twenty_three_factors, twenty_free⟩

end SunflowerResearch
