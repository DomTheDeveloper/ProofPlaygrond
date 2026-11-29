module

public import Research.Tower
public import Research.Lower
public import Research.PrimeSupply

@[expose] public section
open Filter Real

namespace Erdos535
open SunflowerResearch

/-- The unconditional transfer for a fixed uniform template. -/
theorem template_squarefree_eventually {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} (hs : 2 ≤ s) (F : Finset (Finset α)) (hk : 0 < k) (hq : 1 < F.card)
    (hu : ∀ E ∈ F, E.card = k) (hf : ¬ GcdBlocks.HasSunflower s F)
    {c : ℝ} (hc : 0 < c) (hcq : c < log (F.card : ℝ)/(k : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ A, Squarefree n) ∧ ¬ GcdBlocks.HasGcdSubset s A ∧
      (N : ℝ) ^ (c/log (log N)) ≤ (A.card : ℝ) :=
  template_squarefree_of_prime_count SunflowerResearch.prime_count_lower hs F hk hq hu hf hc hcq

/-- The squarefree witnesses already achieve every coefficient below (log 10)/2. -/
theorem sunflower_squarefree_lower {c : ℝ} (hc : 0 < c) (ht : c < log 10/2) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ A, Squarefree n) ∧ ¬ GcdBlocks.HasGcdSubset 3 A ∧
      (N : ℝ) ^ (c/log (log N)) ≤ (A.card : ℝ) := by
  classical
  have logTen : 0 < log 10 := log_pos (by norm_num)
  have hgap : 0 < log 10 - 2*c := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (log 10/(log 10-2*c))
  let t := j+1
  have htj : j ≤ 3^t := by
    have aux (z : ℕ) : z ≤ 3^z := by
      induction z with
      | zero => decide
      | succ z ih =>
        have hh : 0 < 3^z := by positivity
        rw [pow_succ]
        omega
    exact (Nat.le_succ j).trans (aux t)
  have hp : log 10/(log 10-2*c) < ((3^t:ℕ):ℝ) := lt_of_lt_of_le hj (by exact_mod_cast htj)
  have hnodes : 0 < nodes t := by dsimp [t, nodes]; omega
  obtain ⟨hcF, hu, hf⟩ := tower_certificate t
  apply template_squarefree_eventually (by decide : 2 ≤ 3) (members (tower t)) (by positivity) _ hu hf hc
  · apply (lt_div_iff₀ (by positivity)).2
    rw [hcF]
    simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have hrel : 2*(nodes t:ℝ)+1 = (3:ℝ)^t := by exact_mod_cast twice_nodes t
    have hgt : log 10 < (3:ℝ)^t * (log 10 - 2*c) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (div_lt_iff₀ hgap).1 hp
    nlinarith only [hgt, congrArg (fun x : ℝ => x * log 10) hrel]
  · rw [hcF]
    exact Nat.one_lt_pow (by omega) (by decide)

/-- This strengthens the lower-bound variant in FormalConjectures/ErdosProblems/535.lean. -/
theorem sunflower_lower {r : ℕ} (hr : 3 ≤ r) {c : ℝ}
    (hc : 0 < c) (ht : c < log 10/2) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (c/log (log N)) ≤ (f r N : ℝ) := by
  filter_upwards [sunflower_squarefree_lower hc ht] with N hw
  obtain ⟨A, hAN, _, hf, hcA⟩ := hw
  exact hcA.trans (Nat.cast_le.mpr (card_le_f_of_no_tuple hr hAN hf))

/-- A rank-one template gives the petal-dependent coefficient log(r−1). -/
theorem singleton_pool_lower {r : ℕ} (hr : 3 ≤ r) {c : ℝ}
    (hc : 0 < c) (ht : c < log ((r-1:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (c/log (log N)) ≤ (f r N : ℝ) := by
  classical
  let F : Finset (Finset (Fin (r-1))) := Finset.univ.image (fun i => {i})
  have cardF : F.card = r-1 := by
    dsimp only [F]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
    simp
  have unif : ∀ E ∈ F, E.card = 1 := by
    intro E he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    simp
  have free : ¬ GcdBlocks.HasSunflower r F := by
    rintro ⟨g, hi, hm, _⟩
    let e (i : Fin r) : ↥F := ⟨g i, hm i⟩
    have he : Function.Injective e := fun _ _ hh => hi (congrArg Subtype.val hh)
    have bound := Fintype.card_le_of_injective e he
    simp only [Fintype.card_fin, Fintype.card_coe, cardF] at bound
    omega
  have witness := template_squarefree_eventually (by omega : 2 ≤ r) F (by decide : 0 < 1)
    (by rw [cardF]; omega) unif free hc (by simpa [cardF] using ht)
  filter_upwards [witness] with N hw
  obtain ⟨A, hAN, _, hf, hcA⟩ := hw
  exact hcA.trans (Nat.cast_le.mpr (card_le_f_of_no_tuple (le_refl r) hAN hf))

/-- Both finite constructions are available for every r ≥ 3. -/
theorem sunflower_lower_max {r : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c)
    (ht : c < max (log 10/2) (log ((r-1:ℕ):ℝ))) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (c/log (log N)) ≤ (f r N : ℝ) := by
  rcases lt_max_iff.mp ht with h | h
  · exact sunflower_lower hr hc h
  · exact singleton_pool_lower hr hc h

/-- Exact lower-bound declaration in the Google DeepMind formal-conjectures repository. -/
theorem erdos_535.variants.lower_bound : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (c / log (log (N : ℝ))) ≤ (f 3 N : ℝ) := by
  have h : 0 < log 10 := log_pos (by norm_num)
  exact ⟨log 10/4, by linarith, sunflower_lower (by decide) (by linarith) (by linarith)⟩

end Erdos535
