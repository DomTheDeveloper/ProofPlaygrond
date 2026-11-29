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

/-- The three edges of a triangle on three distinct prime labels. -/
def IsPrimeTriangle (t : Finset ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    t = {p * q, p * r, q * r}

/-- Two triangles on disjoint prime labels, expressed by cross-coprimality. -/
def IsTwoPrimeTriangles (s : Finset ℕ) : Prop :=
  ∃ t u : Finset ℕ, s = t ∪ u ∧ IsPrimeTriangle t ∧ IsPrimeTriangle u ∧
    ∀ a ∈ t, ∀ b ∈ u, a.Coprime b

private theorem no_common_prime {s : Finset ℕ} (hs : ∀ n ∈ s, n.IsSemiprime)
    (hf : ¬ HasGcdTriple s) {a b c p : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) : ¬p ∣ c := by
  intro hpc
  have A := gcd_of_shared_prime (hs _ ha) (hs _ hb) hab hp hpa hpb
  have B := gcd_of_shared_prime (hs _ ha) (hs _ hc) hac hp hpa hpc
  have C := gcd_of_shared_prime (hs _ hb) (hs _ hc) hbc hp hpb hpc
  exact hf ⟨a, ha, b, hb, c, hc, hab, hac, hbc, A.trans B.symm, A.trans C.symm⟩

private theorem no_coprime_pair_next_to {s : Finset ℕ} (hf : ¬ HasGcdTriple s)
    {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (gab : a.Coprime b) (gac : a.Coprime c) :
    ¬ b.Coprime c := by
  intro gbc
  exact hf ⟨a, ha, b, hb, c, hc, hab, hac, hbc, gab.gcd_eq_one.trans gac.gcd_eq_one.symm,
    gab.gcd_eq_one.trans gbc.gcd_eq_one.symm⟩

private theorem eq_product_of_two_primes {a p q : ℕ} (ha : a.IsSemiprime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpa : p ∣ a) (hqa : q ∣ a) :
    a = p * q := by
  obtain ⟨r, hr, rfl⟩ := split_at_prime ha hp hpa
  rcases hq.dvd_mul.mp hqa with h | h
  · exact (hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm).elim
  · rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp h]

private theorem triangle_of_intersections {s : Finset ℕ} (hs : ∀ n ∈ s, n.IsSemiprime)
    (hf : ¬ HasGcdTriple s) {a b c : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (gab : ¬a.Coprime b) (gac : ¬a.Coprime c) (gbc : ¬b.Coprime c) :
    IsPrimeTriangle {a,b,c} := by
  obtain ⟨p, hp, pa, pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp gab
  obtain ⟨q, hq, qa, qc⟩ := Nat.Prime.not_coprime_iff_dvd.mp gac
  obtain ⟨r, hr, rb, rc⟩ := Nat.Prime.not_coprime_iff_dvd.mp gbc
  have npc := no_common_prime hs hf ha hb hc hab hac hbc hp pa pb
  have nqb := no_common_prime hs hf ha hc hb hac hab hbc.symm hq qa qc
  have pq : p ≠ q := fun H => npc (H ▸ qc)
  have pr : p ≠ r := fun H => npc (H ▸ rc)
  have qr : q ≠ r := fun H => nqb (H ▸ rb)
  exact ⟨p,q,r,hp,hq,hr,pq,pr,qr,by
    rw [eq_product_of_two_primes (hs _ ha) hp hq pq pa qa,
      eq_product_of_two_primes (hs _ hb) hp hr pr pb rb,
      eq_product_of_two_primes (hs _ hc) hq hr qr qc rc]⟩

private theorem triangle_separates {s t : Finset ℕ} (hs : ∀ n ∈ s, n.IsSemiprime)
    (hf : ¬ HasGcdTriple s) (ht : IsPrimeTriangle t) (hts : t ⊆ s) :
    ∀ a ∈ t, ∀ b ∈ s \ t, a.Coprime b := by
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,rfl⟩ := ht
  let T : Finset ℕ := {p*q,p*r,q*r}
  have A : p*q ∈ T := by simp [T]
  have B : p*r ∈ T := by simp [T]
  have C : q*r ∈ T := by simp [T]
  have ab : p*q ≠ p*r := fun h => qr (Nat.eq_of_mul_eq_mul_left hp.pos h)
  have ac : p*q ≠ q*r := fun h => pr (Nat.eq_of_mul_eq_mul_left hq.pos ((Nat.mul_comm q p).trans h))
  have bc : p*r ≠ q*r := fun h => pq (Nat.eq_of_mul_eq_mul_right hr.pos h)
  intro a ha b hb
  obtain ⟨hbs, hbt⟩ := Finset.mem_sdiff.mp hb
  have ne {x : ℕ} (hx : x ∈ T) : x ≠ b := fun H => hbt (H ▸ hx)
  have np := no_common_prime hs hf (hts A) (hts B) hbs ab (ne A) (ne B) hp
    (dvd_mul_right ..) (dvd_mul_right ..)
  have nq := no_common_prime hs hf (hts A) (hts C) hbs ac (ne A) (ne C) hq
    (dvd_mul_left ..) (dvd_mul_right ..)
  have nr := no_common_prime hs hf (hts B) (hts C) hbs bc (ne B) (ne C) hr
    (dvd_mul_left ..) (dvd_mul_left ..)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact (hp.coprime_iff_not_dvd.mpr np).mul_left (hq.coprime_iff_not_dvd.mpr nq)
  · exact (hp.coprime_iff_not_dvd.mpr np).mul_left (hr.coprime_iff_not_dvd.mpr nr)
  · exact (hq.coprime_iff_not_dvd.mpr nq).mul_left (hr.coprime_iff_not_dvd.mpr nr)

/-- Every six-element obstruction splits into two prime-product triangles with
coprime cross terms. In particular no square can occur in an extremal family. -/
theorem six_obstruction_shape {s : Finset ℕ} (hsize : s.card = 6)
    (hs : ∀ n ∈ s, n.IsSemiprime) (hf : ¬ HasGcdTriple s) : IsTwoPrimeTriangles s := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨pool, hps, hn, good⟩ := discard_neighbors hs hf ha
  obtain ⟨b,c,d,hb,hc,hd,bc,bd,cd⟩ := Finset.two_lt_card_iff.mp (show 2 < pool.card by omega)
  have first {x y : ℕ} (hx : x ∈ pool) (hy : y ∈ pool) (hxy : x ≠ y) : ¬x.Coprime y :=
    no_coprime_pair_next_to hf ha (hps hx) (hps hy) (good x hx).1 (good y hy).1 hxy
      (good x hx).2 (good y hy).2
  let t : Finset ℕ := {b,c,d}
  have tri : IsPrimeTriangle t := triangle_of_intersections hs hf (hps hb) (hps hc) (hps hd)
    bc bd cd (first hb hc bc) (first hb hd bd) (first hc hd cd)
  have hts : t ⊆ s := by
    intro x hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> first | exact hps hb | exact hps hc | exact hps hd
  have htcard : t.card = 3 := by simp [t,bc,bd,cd]
  have hu : (s \ t).card = 3 := by rw [Finset.card_sdiff_of_subset hts, hsize, htcard]
  obtain ⟨e,f,g,ef,eg,fg,rest⟩ := Finset.card_eq_three.mp hu
  have he : e ∈ s \ t := by rw [rest]; simp
  have hh : f ∈ s \ t := by rw [rest]; simp
  have hg : g ∈ s \ t := by rw [rest]; simp
  have cross := triangle_separates hs hf tri hts
  have bt : b ∈ t := by simp [t]
  have other {x y : ℕ} (hx : x ∈ s \ t) (hy : y ∈ s \ t) (hxy : x ≠ y) : ¬x.Coprime y := by
    have bx : b ≠ x := fun H => (Finset.mem_sdiff.mp hx).2 (H ▸ bt)
    have bY : b ≠ y := fun H => (Finset.mem_sdiff.mp hy).2 (H ▸ bt)
    exact no_coprime_pair_next_to hf (hts bt) (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp hy).1 bx bY hxy (cross _ bt _ hx) (cross _ bt _ hy)
  refine ⟨t,s \ t,(Finset.union_sdiff_of_subset hts).symm,tri,?_,cross⟩
  rw [rest]
  exact triangle_of_intersections hs hf (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hh).1
    (Finset.mem_sdiff.mp hg).1 ef eg fg (other he hh ef) (other he hg eg) (other hh hg fg)

private theorem triangle_pairs {t : Finset ℕ} (ht : IsPrimeTriangle t) :
    (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ a.Coprime b) ∧ ¬ HasGcdTriple t := by
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,rfl⟩ := ht
  have AB : (p*q).gcd (p*r) = p := by
    simp [Nat.gcd_mul_left, ((Nat.coprime_primes hq hr).mpr qr).gcd_eq_one]
  have AC : (p*q).gcd (q*r) = q := by
    rw [Nat.mul_comm p q, Nat.gcd_mul_left, ((Nat.coprime_primes hp hr).mpr pr).gcd_eq_one, mul_one]
  have BC : (p*r).gcd (q*r) = r := by
    rw [Nat.gcd_mul_right, ((Nat.coprime_primes hp hq).mpr pq).gcd_eq_one, one_mul]
  have BA := (Nat.gcd_comm (p*r) (p*q)).trans AB
  have CA := (Nat.gcd_comm (q*r) (p*q)).trans AC
  have CB := (Nat.gcd_comm (q*r) (p*r)).trans BC
  constructor
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [Nat.Coprime, hp.ne_one, hq.ne_one, hr.ne_one]
  · rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc,H,K⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> simp_all

/-- Conversely, the union of two prime triangles on disjoint labels is triple-free. -/
theorem IsTwoPrimeTriangles.no_gcd_triple {s : Finset ℕ} (h : IsTwoPrimeTriangles s) :
    ¬ HasGcdTriple s := by
  obtain ⟨t,u,rfl,ht,hu,cross⟩ := h
  obtain ⟨nt,ft⟩ := triangle_pairs ht
  obtain ⟨nu,fu⟩ := triangle_pairs hu
  rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,H,K⟩
  rcases Finset.mem_union.mp ha with at' | au <;>
    rcases Finset.mem_union.mp hb with bt | bu <;> rcases Finset.mem_union.mp hc with ct | cu
  · exact ft ⟨a,at',b,bt,c,ct,ab,ac,bc,H,K⟩
  · exact nt a at' b bt ab (H.trans (cross a at' c cu).gcd_eq_one)
  · exact nt a at' c ct ac (H.symm.trans (cross a at' b bu).gcd_eq_one)
  · exact nu b bu c cu bc (K.symm.trans (cross a at' b bu).gcd_eq_one)
  · exact nt b bt c ct bc (K.symm.trans (cross b bt a au).symm.gcd_eq_one)
  · exact nu a au c cu ac (H.symm.trans (cross b bt a au).symm.gcd_eq_one)
  · exact nu a au b bu ab (H.trans (cross c ct a au).symm.gcd_eq_one)
  · exact fu ⟨a,au,b,bu,c,cu,ab,ac,bc,H,K⟩

/-- Full classification of the extremal families among six distinct semiprimes. -/
theorem six_obstruction_iff {s : Finset ℕ} (hsize : s.card = 6)
    (hs : ∀ n ∈ s, n.IsSemiprime) : ¬ HasGcdTriple s ↔ IsTwoPrimeTriangles s :=
  ⟨six_obstruction_shape hsize hs, IsTwoPrimeTriangles.no_gcd_triple⟩

end PrimeProductProofs
