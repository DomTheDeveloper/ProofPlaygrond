import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
/-!
Bounded-rank square odd parts in an A362684 predecessor fibre.
Sequence source: Kevin L. Schwartz and Christian N. K. Anderson.
Proof of this predecessor statement and formalization: Dom the Developer.
For the bounded-rank abundancy limit method, see Paul Pollack,
"Finiteness theorems for perfect numbers and their kin" (2012), §§2–4.
-/
namespace A362684Lifetimes.BoundedPreimages
open Filter Finset
open scoped Topology

/-- The proper-factor step with negative values clipped at zero. -/
def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4 * x + 1 - (2*x).divisors.sum id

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

private def S (p e : ℕ) : ℕ := ∑ i ∈ range (2*e+1), p^i
private def X (p e : ℕ) : ℕ := p^(2*e)
private noncomputable def R (p e : ℕ) : ℝ := (S p e : ℝ) / X p e

private theorem ratio (p e : ℕ) (hp : 2 ≤ p) :
    R p e = ((p:ℝ) - 1/(X p e : ℝ))/((p:ℝ)-1) := by
  have hh := geom_sum_mul (p:ℝ) (2*e+1)
  have hs : (S p e : ℝ) * ((p:ℝ)-1) = (p:ℝ)^(2*e)*p-1 := by
    simpa [S,pow_succ] using hh
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  unfold R X
  push_cast
  field_simp
  nlinarith [hs]

private theorem Sodd (p e : ℕ) (hp : Odd p) : Odd (S p e) := by
  unfold S
  rw [Finset.odd_sum_iff_odd_card_odd]
  simp [hp.pow]

private theorem local_limit (p e : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n) (ho : ∀ n, Odd (p n)) :
    ∃ A B : ℕ, Odd A ∧ 0 < B ∧ Tendsto (fun n => R (p n) (e n)) U (𝓝 ((A:ℝ)/B)) := by
  rcases alternative p with pinf | ⟨q,hq⟩
  · refine ⟨1,1,by decide,by decide,?_⟩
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
    have qodd : Odd q := hn ▸ ho n
    have qge : 2 ≤ q := hn ▸ hp n
    rcases alternative e with einf | ⟨d,hd⟩
    · refine ⟨q,q-1,qodd,by omega,?_⟩
      have qpos : (1:ℝ) < q := by exact_mod_cast qge
      have high : Tendsto (fun n => 2*e n) U atTop := by
        apply tendsto_atTop.2
        intro b
        filter_upwards [tendsto_atTop.1 einf b] with n hn
        omega
      have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ qpos)).comp high
      have l := (tendsto_const_nhds (x := (q:ℝ))).sub z |>.div_const ((q:ℝ)-1)
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      apply (show Tendsto (fun n => ((q:ℝ)-((q:ℝ)⁻¹)^(2*e n))/((q:ℝ)-1)) U
        (𝓝 ((q:ℝ)/((q:ℝ)-1))) by simpa using l).congr'
      filter_upwards [hq] with n hn
      simp [hn,ratio _ _ qge,X,one_div]
    · refine ⟨S q d,X q d,Sodd _ _ qodd,pow_pos (by omega : 0 < q) _,?_⟩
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
    (hy : 2 < y) (hit : step (2^a * ∏ i, (p i)^(2*e i)) = y) :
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
the square-odd-part predecessors of an active target are bounded. Zero
exponents allow padding by unused odd primes. -/
theorem bounded_square_predecessors (a r y : ℕ) (hy : 2 < y) :
    ∃ C : ℕ, ∀ p e : Fin r → ℕ, (∀ i, (p i).Prime) → (∀ i, Odd (p i)) →
      Function.Injective p → step (2^a * ∏ i, (p i)^(2*e i)) = y →
      2^a * ∏ i, (p i)^(2*e i) ≤ C := by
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
    (fun n => (hp n i).two_le) (fun n => ho n i)
  choose A B hA hB lim using loc
  have plim := tendsto_finsetProd univ (fun i _ => lim i)
  have van := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow
  have last := (van.const_mul ((y:ℝ)-1)).add (plim.const_mul (4*(2:ℝ)^a-1))
  have equal : (4*(2:ℝ)^a) = (4*(2:ℝ)^a-1)*∏ i, ((A i:ℝ)/B i) := by
    apply tendsto_nhds_unique (f := fun _ : ℕ => 4*(2:ℝ)^a) (l := U) tendsto_const_nhds
    have h := last.congr' (Eventually.of_forall fun n => (normalized (p n) (e n)
      (hp n) (ho n) (hi n) hy (hit n)).symm)
    simpa using h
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
  have prodOdd (s : Finset (Fin r)) : Odd (∏ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih => rw [prod_insert h]; exact (hA i).mul ih
  have hmOdd : Odd M := by rw [Nat.odd_iff]; omega
  have both := Nat.odd_iff.mp (hmOdd.mul (prodOdd univ))
  rw [← natEq, Nat.mul_mod] at both
  simp [Nat.mul_mod] at both

#print axioms bounded_square_predecessors
end A362684Lifetimes.BoundedPreimages
