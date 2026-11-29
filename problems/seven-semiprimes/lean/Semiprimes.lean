module

public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Data.Finset.Card

/-! A sharp constant-gcd triple theorem for products of two primes, including squares. -/

@[expose] public section

namespace PrimeProductProofs

def SquarefreeSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

theorem SquarefreeSemiprime.isSemiprime {n : ℕ} (h : SquarefreeSemiprime n) : n.IsSemiprime := by
  obtain ⟨p, q, hp, hq, _, rfl⟩ := h
  exact hp.mul_isAlmostPrime_two hq

def HasGcdTriple (s : Finset ℕ) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c

private theorem exists_prime_pair {n : ℕ} (hn : n.IsSemiprime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  have hlen : n.primeFactorsList.length = 2 := by
    simpa only [ArithmeticFunction.cardFactors_apply] using hn.2
  obtain ⟨p, q, hf⟩ := List.length_eq_two.mp hlen
  refine ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hf]),
    Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hf]), ?_⟩
  simpa [hf] using (Nat.prod_primeFactorsList hn.1).symm

private theorem split_at_prime {n p : ℕ} (hn : n.IsSemiprime)
    (hp : p.Prime) (hpn : p ∣ n) : ∃ q, q.Prime ∧ n = p * q := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_prime_pair hn
  rcases hp.dvd_mul.mp hpn with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hu).mp h
    exact ⟨v, hv, rfl⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hv).mp h
    exact ⟨u, hu, Nat.mul_comm _ _⟩

private theorem gcd_of_shared_prime {a b p : ℕ} (ha : a.IsSemiprime)
    (hb : b.IsSemiprime) (hab : a ≠ b) (hp : p.Prime) (hpa : p ∣ a)
    (hpb : p ∣ b) : a.gcd b = p := by
  obtain ⟨u, hu, rfl⟩ := split_at_prime ha hp hpa
  obtain ⟨v, hv, rfl⟩ := split_at_prime hb hp hpb
  have huv : u ≠ v := fun h => hab (congrArg (p * ·) h)
  simp [Nat.gcd_mul_left, ((Nat.coprime_primes hu hv).mpr huv).gcd_eq_one]

private theorem at_most_one_other {s : Finset ℕ}
    (hs : ∀ n ∈ s, n.IsSemiprime) (hfree : ¬ HasGcdTriple s)
    {a p : ℕ} (ha : a ∈ s) (hp : p.Prime) (hpa : p ∣ a) :
    ((s.erase a).filter (p ∣ ·)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hb', hpb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc', hpc⟩ := Finset.mem_filter.mp hc
  obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb'
  obtain ⟨hca, hcs⟩ := Finset.mem_erase.mp hc'
  by_contra hbc
  have hab := gcd_of_shared_prime (hs a ha) (hs b hbs) hba.symm hp hpa hpb
  have hac := gcd_of_shared_prime (hs a ha) (hs c hcs) hca.symm hp hpa hpc
  have hbc' := gcd_of_shared_prime (hs b hbs) (hs c hcs) hbc hp hpb hpc
  exact hfree ⟨a, ha, b, hbs, c, hcs, hba.symm, hca.symm, hbc,
    hab.trans hac.symm, hab.trans hbc'.symm⟩

/-- In a triple-free family, selecting one member eliminates at most three
members, including itself, from the pool for a pairwise coprime selection. -/
private theorem discard_neighbors {s : Finset ℕ}
    (hs : ∀ n ∈ s, n.IsSemiprime) (hfree : ¬ HasGcdTriple s)
    {a : ℕ} (ha : a ∈ s) :
    ∃ t ⊆ s, s.card ≤ t.card + 3 ∧ ∀ b ∈ t, a ≠ b ∧ a.gcd b = 1 := by
  obtain ⟨p, q, hp, hq, heq⟩ := exists_prime_pair (hs a ha)
  have hp1 := at_most_one_other hs hfree ha hp (heq ▸ dvd_mul_right p q)
  have hq1 := at_most_one_other hs hfree ha hq (heq ▸ dvd_mul_left q p)
  let u := (s.erase a).filter fun b => ¬p ∣ b
  let t := u.filter fun b => ¬q ∣ b
  have hus : u ⊆ s.erase a := Finset.filter_subset _ _
  have ht : t ⊆ u := Finset.filter_subset _ _
  have hq2 : (u.filter (q ∣ ·)).card ≤ 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hus)).trans hq1
  have countP := Finset.card_filter_add_card_filter_not (s := s.erase a) (p ∣ ·)
  have countQ := Finset.card_filter_add_card_filter_not (s := u) (q ∣ ·)
  change ((s.erase a).filter (p ∣ ·)).card + u.card = (s.erase a).card at countP
  change (u.filter (q ∣ ·)).card + t.card = u.card at countQ
  have erased := Finset.card_erase_of_mem ha
  refine ⟨t, ht.trans (hus.trans (Finset.erase_subset _ _)), by omega, ?_⟩
  intro b hb
  obtain ⟨hbu, hqb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hbe, hpb⟩ := Finset.mem_filter.mp hbu
  refine ⟨(Finset.mem_erase.mp hbe).1.symm, ?_⟩
  rw [heq]
  exact ((hp.coprime_iff_not_dvd.mpr hpb).mul_left (hq.coprime_iff_not_dvd.mpr hqb)).gcd_eq_one

private theorem triple_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    HasGcdTriple s → HasGcdTriple t := by
  rintro ⟨a, ha, b, hb, c, hc, rest⟩
  exact ⟨a, hst ha, b, hst hb, c, hst hc, rest⟩

theorem seven_semiprimes_including_squares {s : Finset ℕ} (hsize : 7 ≤ s.card)
    (hs : ∀ n ∈ s, n.IsSemiprime) : HasGcdTriple s := by
  by_contra hfree
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨t, hts, ht, hcopA⟩ := discard_neighbors hs hfree ha
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  obtain ⟨u, hut, hu, hcopB⟩ :=
    discard_neighbors (fun n hn => hs n (hts hn)) (fun h => hfree (triple_mono hts h)) hb
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
  obtain ⟨hab, gab⟩ := hcopA b hb
  obtain ⟨hac, gac⟩ := hcopA c (hut hc)
  obtain ⟨hbc, gbc⟩ := hcopB c hc
  exact hfree ⟨a, ha, b, hts hb, c, hts (hut hc), hab, hac, hbc,
    gab.trans gac.symm, gab.trans gbc.symm⟩

theorem seven_semiprimes {s : Finset ℕ} (hsize : 7 ≤ s.card)
    (hs : ∀ n ∈ s, SquarefreeSemiprime n) : HasGcdTriple s :=
  seven_semiprimes_including_squares hsize (fun n hn => (hs n hn).isSemiprime)

def sixExample : Finset ℕ := {15, 21, 35, 143, 187, 221}

theorem six_example_sharp : sixExample.card = 6 ∧
    (∀ n ∈ sixExample, SquarefreeSemiprime n) ∧ ¬ HasGcdTriple sixExample := by
  refine ⟨by decide, ?_, ?_⟩
  · intro n hn
    simp only [sixExample, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 5, by decide, by decide, by decide, rfl⟩
    · exact ⟨3, 7, by decide, by decide, by decide, rfl⟩
    · exact ⟨5, 7, by decide, by decide, by decide, rfl⟩
    · exact ⟨11, 13, by decide, by decide, by decide, rfl⟩
    · exact ⟨11, 17, by decide, by decide, by decide, rfl⟩
    · exact ⟨13, 17, by decide, by decide, by decide, rfl⟩
  · unfold HasGcdTriple sixExample
    decide

theorem seven_is_least (k : ℕ) :
    (∀ s : Finset ℕ, k ≤ s.card → (∀ n ∈ s, SquarefreeSemiprime n) → HasGcdTriple s)
      ↔ 7 ≤ k := by
  constructor
  · intro h
    obtain ⟨hc, hs, hf⟩ := six_example_sharp
    by_contra! hsmall
    exact hf (h sixExample (by omega) hs)
  · exact fun h _ hk hs => seven_semiprimes (h.trans hk) hs

theorem seven_is_least_including_squares (k : ℕ) :
    (∀ s : Finset ℕ, k ≤ s.card → (∀ n ∈ s, n.IsSemiprime) → HasGcdTriple s)
      ↔ 7 ≤ k := by
  constructor
  · intro h
    exact (seven_is_least k).mp (fun s hk hs => h s hk (fun n hn => (hs n hn).isSemiprime))
  · exact fun h _ hk hs => seven_semiprimes_including_squares (h.trans hk) hs

/-- Seven is the least size forcing three distinct semiprimes with equal pairwise gcds. -/
theorem sharp_threshold :
    IsLeast {k : ℕ | ∀ s : Finset ℕ, k ≤ s.card → (∀ n ∈ s, n.IsSemiprime) → HasGcdTriple s} 7 :=
  ⟨(seven_is_least_including_squares 7).mpr le_rfl,
    fun k hk => (seven_is_least_including_squares k).mp hk⟩

end PrimeProductProofs
