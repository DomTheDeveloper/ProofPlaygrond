import CoveredGroups

/-! Public bit-width bounds for the actual product of local cyclic groups. -/
namespace Antiprime.PublicBounds

variable (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H]
  [IsCyclic G] [IsCyclic H]

/-- An actual one-sample failure event. -/
def Miss (u s : ℕ) (steps : List ℕ) (z : G × H) : Prop :=
  ¬ Chain.wins z.1 z.2 u s steps

noncomputable def missRate (u s : ℕ) (steps : List ℕ) : ℚ :=
  (Nat.card {z : G × H // Miss G H u s steps z} : ℚ) / Nat.card (G × H)

noncomputable def twoMissRate (u s : ℕ) (steps : List ℕ) : ℚ :=
  (Nat.card {z : (G × H) × (G × H) //
    Miss G H u s steps z.1 ∧ Miss G H u s steps z.2} : ℚ) /
      Nat.card ((G × H) × (G × H))

omit [Finite G] [Finite H] [IsCyclic G] [IsCyclic H] in
theorem twoMissRate_eq (u s : ℕ) (steps : List ℕ) :
    twoMissRate G H u s steps = (missRate G H u s steps)^2 := by
  let F := Miss G H u s steps
  have h := Nat.card_congr (Equiv.subtypeProdEquivProd (p := F) (q := F))
  unfold twoMissRate missRate
  rw [h, Nat.card_prod, Nat.card_prod (G×H) (G×H)]
  push_cast
  ring

/-- For an input below 2^(2w), stage bound 2^(w-1) covers the residual order
of the smaller-prime component. The three conclusions count literal group
samples, using the actual dyadic and residual identity checkpoints. -/
theorem public_width_bounds (p q w u s e h : ℕ) (steps : List ℕ)
    (hpq : q < p) (hq : 1 < q) (hpOdd : Odd p) (hqOdd : Odd q)
    (hw : 0 < w) (hN : p*q < 2^(2*w)) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hCommon : (Nat.card G).gcd (Nat.card H) = 2^e*h)
    (shiftG : Nat.card G + 1=p ∨ Nat.card G=p+1)
    (shiftH : Nat.card H + 1=q ∨ Nat.card H=q+1)
    (hs : ∀ z ∈ steps, Stage.primePower z)
    (hL : steps.prod = Budget.coveredLcm (2^(w-1))) :
    1/2 ≤ 1-missRate G H u s steps ∧
    3/4 ≤ 1-twoMissRate G H u s steps ∧
    (Twin.twinSplit (p*q)=some (q,p) ∨ 3/4 ≤ 1-missRate G H u s steps) := by
  let g := 2^e*h
  let a := Nat.card G/g
  let b := Nat.card H/g
  have evenG : 2 ∣ Nat.card G := by obtain ⟨i,hi⟩ := hpOdd; omega
  have evenH : 2 ∣ Nat.card H := by obtain ⟨i,hi⟩ := hqOdd; omega
  have he : 1 ≤ e := by
    have even := Nat.dvd_gcd evenG evenH
    rw [hCommon] at even
    by_contra! hc
    have ez : e=0 := by omega
    rw [ez] at even
    simp only [pow_zero,one_mul] at even
    obtain ⟨i,hi⟩ := ho
    omega
  have rightGcd : (Nat.card H).gcd (Nat.card G) = g := (Nat.gcd_comm ..).trans hCommon
  have hcop : a.Coprime b := by
    dsimp [a,b,g]
    rw [← hCommon]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ Nat.card_pos)
  have hold := Budget.residual_le_and_dvd hw hpq.le hN (Nat.card_pos (α := H))
    (by omega : Nat.card H ≤ q+1) evenH evenG
  have cover : b ∣ steps.prod := by
    rw [hL]
    simpa only [rightGcd] using hold.2
  have formula := CoveredGroups.covered_probability G H u s e h a b hu ho hG hH
    rfl rfl hcop steps hs (Or.inr cover)
  change 1-missRate G H u s steps = _ at formula
  have sizeG : Nat.card G = g*a := by
    change Nat.card G = (2^e*h)*(Nat.card G/(2^e*h))
    rw [Nat.mul_comm, Nat.div_mul_cancel (hG ▸ Nat.gcd_dvd_left _ _)]
  have sizeH : Nat.card H = g*b := by
    change Nat.card H = (2^e*h)*(Nat.card H/(2^e*h))
    rw [Nat.mul_comm, Nat.div_mul_cancel (hH ▸ Nat.gcd_dvd_left _ _)]
  have ha : a ≠ 0 := by intro haz; have := Nat.card_pos (α:=G); simp [sizeG,haz] at this
  have hb : b ≠ 0 := by intro hbz; have := Nat.card_pos (α:=H); simp [sizeH,hbz] at this
  have xy : 0 < a*b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  have prodOne : (1:ℚ) ≤ a*b := by exact_mod_cast xy
  have hpowN : 4 ≤ (4:ℕ)^e := Nat.pow_le_pow_right (by decide : 0 < 4) he
  have hpow : (4:ℚ) ≤ 4^e := by exact_mod_cast hpowN
  have denom : (0:ℚ) < 3*4^e*(a*b) := by positivity
  have hbnd (c : ℚ) (hc : c ≤ (a:ℚ)*b) :
      c*(4:ℚ)^e ≤ 4^e*(a*b) := by
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left hc (by positivity : (0:ℚ) ≤ 4^e)
  have half : (1/2:ℚ) ≤ 1 - missRate G H u s steps := by
    rw [formula]
    have y : ((4:ℚ)^e+2)/(3*4^e*(a*b)) ≤ 1/2 := by
      apply (div_le_iff₀ denom).2
      nlinarith [hbnd 1 prodOne]
    linarith
  have mf : 0 ≤ missRate G H u s steps := by unfold missRate; positivity
  refine ⟨half, ?_, ?_⟩
  · rw [twoMissRate_eq]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-missRate G H u s steps)
      (by linarith : 0 ≤ 1/2+missRate G H u s steps)]
  · by_cases one : a*b=1
    · left
      exact Twin.precheck_hits hq
        (Twin.equal_shifted_orders hpq shiftG shiftH (Twin.trivial_residual sizeG sizeH one)).1
    · right
      have hn : 2 ≤ a*b := by omega
      have two : (2:ℚ) ≤ a*b := by exact_mod_cast hn
      rw [formula]
      have y : ((4:ℚ)^e+2)/(3*4^e*(a*b)) ≤ 1/4 := by
        apply (div_le_iff₀ denom).2
        nlinarith [hbnd 2 two]
      linarith

end Antiprime.PublicBounds

namespace Antiprime.PublicBounds

/-- A concrete public schedule, grouping equal prime factors of the stage lcm. -/
noncomputable def groupedSchedule (L : ℕ) : List ℕ :=
  let K := Budget.coveredLcm L
  K.primeFactors.toList.map (fun p => p^(K.factorization p))

theorem groupedSchedule_spec (L : ℕ) :
    (∀ z ∈ groupedSchedule L, Stage.primePower z) ∧
      (groupedSchedule L).prod=Budget.coveredLcm L := by
  let K := Budget.coveredLcm L
  have hn : K ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro x hx
    change x ≠ 0
    have h := (Finset.mem_Icc.mp hx).1
    omega
  constructor
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact ⟨p,K.factorization p,Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp),rfl⟩
  · change (K.primeFactors.toList.map (fun p => p^(K.factorization p))).prod=K
    rw [Finset.prod_map_toList]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The actual-sample bounds with the grouped steps supplied from the bit width alone. -/
theorem public_schedule_bounds (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (p q w u s e h : ℕ)
    (hpq : q < p) (hq : 1 < q) (hpOdd : Odd p) (hqOdd : Odd q)
    (hw : 0 < w) (hN : p*q < 2^(2*w)) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hCommon : (Nat.card G).gcd (Nat.card H) = 2^e*h)
    (shiftG : Nat.card G + 1=p ∨ Nat.card G=p+1)
    (shiftH : Nat.card H + 1=q ∨ Nat.card H=q+1) :
    let steps := groupedSchedule (2^(w-1))
    1/2 ≤ 1-missRate G H u s steps ∧
    3/4 ≤ 1-twoMissRate G H u s steps ∧
    (Twin.twinSplit (p*q)=some (q,p) ∨ 3/4 ≤ 1-missRate G H u s steps) :=
  public_width_bounds G H p q w u s e h _ hpq hq hpOdd hqOdd hw hN hu ho hG hH
    hCommon shiftG shiftH (groupedSchedule_spec _).1 (groupedSchedule_spec _).2

end Antiprime.PublicBounds
