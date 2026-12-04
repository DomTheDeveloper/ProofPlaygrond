import Unbounded
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
/-!
Bounded-rank odd parts with arbitrary exponents in an A362684 predecessor fibre.
Sequence source: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer. Adapted from the square-odd-part proof in DomTheDeveloper/math#333.
For H. N. Shapiro’s bounded-rank limit argument, see Paul Pollack,
"Finiteness theorems for perfect numbers and their kin" (2012), §§2–4.
-/
namespace A362684Lifetimes.GeneralPreimages
open Filter Finset
open scoped Topology

private noncomputable abbrev U := (hyperfilter ℕ).toFilter

private theorem alternative (f : ℕ → ℕ) :
    Tendsto f U atTop ∨ ∃ c, ∀ᶠ n in U, f n = c := by
  rcases ((hyperfilter ℕ).map f).le_cofinite_or_eq_pure with h|⟨c,h⟩
  · exact Or.inl (h.trans_eq Nat.cofinite_eq_atTop)
  · right
    refine ⟨c, ?_⟩
    have h' : Tendsto f U (pure c) := by
      change (((hyperfilter ℕ).map f : Ultrafilter ℕ) : Filter ℕ) ≤ _
      rw [h]
      rfl
    exact h'.eventually (by simp : ∀ᶠ j in pure c, j=c)

private def S (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i
private def X (p e : ℕ) : ℕ := p^e
private noncomputable def R (p e : ℕ) : ℝ := (S p e : ℝ) / X p e

private theorem ratio (p e : ℕ) (hp : 2 ≤ p) :
    R p e = ((p:ℝ) - 1/(X p e : ℝ))/((p:ℝ)-1) := by
  have hh := geom_sum_mul (p:ℝ) (e+1)
  have hs : (S p e : ℝ) * ((p:ℝ)-1) = (p:ℝ)^e*p-1 := by
    simpa [S,pow_succ] using hh
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  unfold R X
  push_cast
  field_simp
  nlinarith [hs]

private def Lower (p e : ℕ → ℕ) (A B : ℕ) : Prop :=
  ∀ᶠ n in U, (A:ℝ)/B ≤ R (p n) (e n) ∧ B ∣ (p n)^(e n)

private theorem local_limit (p e : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n) :
    ∃ A B : ℕ, (Lower p e A B ∨ ((∀ᶠ n in U, p n = A) ∧ B = A-1)) ∧
      0 < B ∧ Tendsto (fun n => R (p n) (e n)) U (𝓝 ((A:ℝ)/B)) := by
  rcases alternative p with pinf | ⟨q,hq⟩
  · refine ⟨1,1,Or.inl (.of_forall fun n => by
      refine ⟨?_,one_dvd _⟩
      have one : 1 ≤ X (p n) (e n) := Nat.one_le_pow _ _ (by have := hp n; omega)
      have hR : (1:ℝ) ≤ X (p n) (e n) := by exact_mod_cast one
      have hpr : (1:ℝ) < p n := by exact_mod_cast (show 1 < p n from hp n)
      simp only [Nat.cast_one,div_one]
      rw [ratio _ _ (hp n)]
      apply (le_div_iff₀ (by linarith)).2
      linarith [(div_le_one (by linarith : (0:ℝ) < X (p n) (e n))).2 hR]),by decide,?_⟩
    simp only [Nat.cast_one, div_one]
    have pm : Tendsto (fun n => p n - 1) U atTop := by
      refine tendsto_atTop.2 (fun b => ?_)
      filter_upwards [(tendsto_atTop.1 pinf (b+1))] with n hn
      omega
    have upper := tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp pm)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (1:ℝ))
      (h := fun n => 1 + 1 / ((p n - 1 : ℕ) : ℝ)) tendsto_const_nhds (by simpa using upper)
    all_goals
      intro n
      have hn := hp n
      have hpr : (1:ℝ) < p n := by exact_mod_cast hn
      have hx : 1 ≤ X (p n) (e n) := Nat.one_le_pow _ _ (by omega)
      have hx' : (1:ℝ) ≤ X (p n) (e n) := by exact_mod_cast hx
      dsimp only
      rw [ratio _ _ hn]
    · apply (le_div_iff₀ (by linarith)).2
      linarith [(div_le_one (by linarith : (0:ℝ) < X (p n) (e n))).2 hx']
    · rw [Nat.cast_sub (by omega : 1 ≤ p n)]
      push_cast
      field_simp
      nlinarith
  · have ⟨n,hn⟩ := hq.exists
    have qge : 2 ≤ q := hn ▸ hp n
    rcases alternative e with einf | ⟨d,hd⟩
    · refine ⟨q,q-1,Or.inr ⟨hq,rfl⟩,by omega,?_⟩
      have qpos : (1:ℝ) < q := by exact_mod_cast qge
      have high : Tendsto (fun n => e n) U atTop := by
        apply tendsto_atTop.2
        intro b
        filter_upwards [tendsto_atTop.1 einf b] with n hn
        omega
      have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ qpos)).comp high
      have l := (tendsto_const_nhds (x := (q:ℝ))).sub z |>.div_const ((q:ℝ)-1)
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      apply (show Tendsto (fun n => ((q:ℝ)-((q:ℝ)⁻¹)^(e n))/((q:ℝ)-1)) U
        (𝓝 ((q:ℝ)/((q:ℝ)-1))) by simpa using l).congr'
      filter_upwards [hq] with n hn
      simp [hn,ratio _ _ qge,X,one_div]
    · refine ⟨S q d,X q d,Or.inl (by
        filter_upwards [hq,hd] with n hn he
        simp [hn,he,R,X]),pow_pos (by omega : 0 < q) _,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hq,hd] with n hn he
      simp [hn,he,R]

open ArithmeticFunction
private theorem cop_two {p : ℕ} (hp : p.Prime) (ho : Odd p) : Nat.Coprime 2 p := by
  apply (Nat.coprime_primes Nat.prime_two hp).2
  rintro rfl
  exact (by decide : ¬ Odd 2) ho

private theorem normalized {a y r : ℕ} (p e : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, Odd (p i)) (hi : Function.Injective p)
    (hy : 2 < y) (hit : step (2^a * ∏ i, (p i)^(e i)) = y) :
    (4*(2:ℝ)^a) =
      ((y:ℝ)-1)*(1/((∏ i, X (p i) (e i) : ℕ):ℝ)) +
        (4*(2:ℝ)^a-1)*∏ i, R (p i) (e i) := by
  let N := ∏ i, X (p i) (e i)
  have nx : 0 < N := prod_pos fun i _ => pow_pos (hp i).pos _
  have hc : Nat.Coprime (2^(a+1)) N :=
    Nat.Coprime.prod_right fun i _ => ((cop_two (hp i) (ho i)).pow_left _).pow_right _
  have hpiece : (sigma 1) N = ∏ i, S (p i) (e i) := by
    rw [show N = ∏ i, X (p i) (e i) by rfl,
      isMultiplicative_sigma.map_prod]
    · exact prod_congr rfl (fun i _ => sigma_one_apply_prime_pow (hp i))
    · intro i _ j _ h
      exact (((Nat.coprime_primes (hp i) (hp j)).2 (hi.ne h)).pow_left _).pow_right _
  have hgeom := geom_sum_mul_add (1:ℕ) (a+2)
  have htwo : (sigma 1) (2^(a+1))+1 = 4*2^a := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa [pow_add, mul_comm] using hgeom
  change step (2^a*N) = y at hit
  have nz : 2^a*N ≠ 0 := by positivity
  simp only [step,nz,↓reduceIte] at hit
  change 4*(2^a*N)+1 - (∑ d ∈ (2*(2^a*N)).divisors,d) = y at hit
  rw [← sigma_one_apply,show 2*(2^a*N)=2^(a+1)*N by ring,
    isMultiplicative_sigma.map_mul_of_coprime hc,hpiece] at hit
  have total : 4*(2^a*N)+1 = y+(sigma 1) (2^(a+1))*(∏ i,S (p i) (e i)) := by omega
  have tR := congrArg (fun n : ℕ => (n:ℝ)) total
  have mR := congrArg (fun n : ℕ => (n:ℝ)) htwo
  push_cast at tR mR
  have hnR : (0:ℝ) < N := by exact_mod_cast nx
  simp only [R, prod_div_distrib, ← Nat.cast_prod]
  change _ = ((y:ℝ)-1)*(1/(N:ℝ)) +
    (4*(2:ℝ)^a-1)*(((∏ i, S (p i) (e i) : ℕ):ℝ)/(N:ℝ))
  field_simp
  push_cast
  linear_combination tR + (∏ i, (S (p i) (e i) : ℝ))*mR

/-- At fixed two-adic exponent and fixed number of distinct odd primes,
all predecessors of an active target are bounded. Zero
exponents allow padding by unused odd primes. -/
theorem bounded_predecessors (a r y : ℕ) (hy : 2 < y) :
    ∃ C : ℕ, ∀ p e : Fin r → ℕ, (∀ i, (p i).Prime) → (∀ i, Odd (p i)) →
      Function.Injective p → step (2^a * ∏ i, (p i)^(e i)) = y →
      2^a * ∏ i, (p i)^(e i) ≤ C := by
  classical
  by_contra! bad
  choose p e hp ho hi hit large using fun n => bad (2^a*n)
  let N (n : ℕ) := ∏ i, X (p n i) (e n i)
  have grow : Tendsto N U atTop := by
    apply tendsto_atTop.2
    intro b
    have h := (eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [h] with n hn
    have lt : n < N n := Nat.lt_of_mul_lt_mul_left (large n)
    omega
  have loc (i : Fin r) := local_limit (fun n => p n i) (fun n => e n i)
    (fun n => (hp n i).two_le)
  choose A B shape hB lim using loc
  have plim := tendsto_finsetProd univ (fun i _ => lim i)
  have van := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow
  have last := (van.const_mul ((y:ℝ)-1)).add (plim.const_mul (4*(2:ℝ)^a-1))
  have equal : (4*(2:ℝ)^a) = (4*(2:ℝ)^a-1)*∏ i, ((A i:ℝ)/B i) := by
    apply tendsto_nhds_unique (f := fun _ : ℕ => 4*(2:ℝ)^a) (l := U) tendsto_const_nhds
    have h := last.congr' (Eventually.of_forall fun n => (normalized (p n) (e n)
      (hp n) (ho n) (hi n) hy (hit n)).symm)
    simpa using h
  have same := equal
  have posB : 0 < ∏ i, B i := prod_pos (fun i _ => hB i)
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod] at equal
  field_simp at equal
  let M := 4*2^a-1
  have hm : M+1=4*2^a := by dsimp [M]; have := Nat.two_pow_pos a; omega
  have hmR : (M:ℝ)=4*(2:ℝ)^a-1 := by
    have eqR : (M:ℝ)+1=4*(2:ℝ)^a := by exact_mod_cast hm
    linarith
  rw [← hmR] at equal
  have natEq : 4*2^a*(∏ i,B i)=M*(∏ i,A i) := by exact_mod_cast equal
  let bads := univ.filter (fun i => ¬ Lower (fun n => p n i) (fun n => e n i) (A i) (B i))
  by_cases hbad : bads.Nonempty
  · obtain ⟨i,hiBad,hmax⟩ := bads.exists_max_image A hbad
    have frozen (j) (hj : j ∈ bads) := (shape j).resolve_left (mem_filter.mp hj).2
    have fI := frozen i hiBad
    obtain ⟨n, hn⟩ := fI.1.exists
    have hprime : (A i).Prime := hn ▸ hp n i
    have hodd : Odd (A i) := hn ▸ ho n i
    have ndTwo : ¬ A i ∣ 2 := by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 d
      exact (by decide : ¬ Odd 2) (eq ▸ hodd)
    have divides : A i ∣ M*(∏ j, A j) :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem A (mem_univ i)) M
    rw [← natEq] at divides
    have ndK : ¬ A i ∣ 4*2^a := by
      rw [show 4*2^a = 2^(a+2) by ring]
      exact fun d => ndTwo (hprime.dvd_of_dvd_pow d)
    have db := (hprime.dvd_mul.mp divides).resolve_left ndK
    obtain ⟨j,_,hdj⟩ := (hprime.prime.dvd_finsetProd_iff B).mp db
    by_cases bj : j ∈ bads
    · have small := hmax j bj
      have den := (frozen j bj).2
      have bigger := Nat.le_of_dvd (hB j) hdj
      have ajpos : 0 < A j := by have := hB j; omega
      exact (Nat.not_lt_of_ge small) ((den ▸ bigger).trans_lt (Nat.sub_lt ajpos (by decide)))
    · have low : Lower (fun n => p n j) (fun n => e n j) (A j) (B j) := by
        simpa [bads] using bj
      obtain ⟨t, hti, htj⟩ := (fI.1.and low).exists
      have dp := hprime.dvd_of_dvd_pow (hdj.trans htj.2)
      have eq := (Nat.prime_dvd_prime_iff_eq hprime (hp t j)).mp dp
      have ij := hi t (hti.trans eq)
      exact bj (ij ▸ hiBad)
  · have allLow (i) : Lower (fun n => p n i) (fun n => e n i) (A i) (B i) := by
      by_contra h
      exact hbad ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have ev := (Filter.eventually_all.mpr allLow).exists
    obtain ⟨n,hn⟩ := ev
    have ple := Finset.prod_le_prod₀ (s := (univ : Finset (Fin r)))
      (fun i _ => show (0:ℝ) ≤ (A i:ℝ)/B i by positivity) (fun i _ => (hn i).1)
    have norm := normalized (p n) (e n) (hp n) (ho n) (hi n) hy (hit n)
    have nb : (0:ℝ) < ↑(∏ i,X (p n i) (e n i)) := by
      exact_mod_cast prod_pos (fun i _ => pow_pos (hp n i).pos (e n i))
    have corr : (0:ℝ) < ((y:ℝ)-1)*(1/↑(∏ i,X (p n i) (e n i))) :=
      mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < y by omega))) (by positivity)
    have pos : (0:ℝ) ≤ 4*(2:ℝ)^a-1 := by
      have : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
      linarith
    linarith [mul_le_mul_of_nonneg_left ple pos]

/-- The entire fibre with bounded odd rank at fixed two-adic valuation is finite. -/
theorem finite_predecessors (a r y : ℕ) (hy : 2 < y) :
    {x : ℕ | ∃ N : ℕ, Odd N ∧ N.primeFactors.card ≤ r ∧
      x = 2^a*N ∧ step x = y}.Finite := by
  classical
  choose C bound using fun k => bounded_predecessors a k y hy
  apply (Set.finite_Iic (∑ k ∈ range (r+1), C k)).subset
  rintro x ⟨N, oddN, rank, rfl, hit⟩
  have nz : N ≠ 0 := fun h => (by decide : ¬ Odd 0) (h ▸ oddN)
  let u := (Fintype.equivFinOfCardEq (Fintype.card_coe N.primeFactors)).symm
  let p := fun i => (u i : ℕ)
  have hp (i) : (p i).Prime := Nat.prime_of_mem_primeFactors (u i).2
  have ho (i) : Odd (p i) := by
    apply (hp i).odd_of_ne_two
    intro h
    have d := Nat.dvd_of_mem_primeFactors (u i).2
    change p i ∣ N at d
    rw [h] at d
    exact (Nat.not_even_iff_odd.mpr oddN) (even_iff_two_dvd.mpr d)
  have inj : Function.Injective p := Subtype.val_injective.comp u.injective
  have product : (∏ i, p i ^ N.factorization (p i)) = N := by
    exact (u.prod_comp (fun q : N.primeFactors => (q : ℕ)^N.factorization q)).trans
      (Nat.prod_primeFactors_coe_pow_factorization nz).symm
  have b := bound N.primeFactors.card p (fun i => N.factorization (p i)) hp ho inj
  rw [product] at b
  exact (b hit).trans (single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega)))

#print axioms finite_predecessors
end A362684Lifetimes.GeneralPreimages
