import FiniteBudgetLaw

/-! # The sharp coverage threshold at three quarters -/
namespace Antiprime.BudgetThreshold

/-- The rational expression in the finite-budget theorem. -/
def rate (e a b K : ℕ) : ℚ :=
  1 - (((a-a.gcd K : ℕ):ℚ)*((b-b.gcd K : ℕ):ℚ) + ((4:ℚ)^e+2)/(3*4^e))/(a*b)

private theorem unseen {a K d r : ℕ} (ha : 0 < a) (h : ¬a ∣ K)
    (hd : d ∣ K) (mul : a=d*r) : 2 ≤ r := by
  rcases r with _ | r
  · simp at mul; omega
  · cases r with
    | zero => simp at mul; exact (h (mul ▸ hd)).elim
    | succ _ => omega

private theorem pair_survival {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (cop : r.Coprime s) : r*s ≤ 3*((r-1)*(s-1)) := by
  have either : 3 ≤ r ∨ 3 ≤ s := by
    by_contra! h
    have r2 : r=2 := by omega
    have s2 : s=2 := by omega
    rw [r2,s2] at cop
    norm_num at cop
  have bound {x y : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y) : x*y ≤ 3*((x-1)*(y-1)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hy
    have xx : 2+i-1 = 1+i := by omega
    have yy : 3+j-1 = 2+j := by omega
    rw [xx, yy]
    nlinarith
  rcases either with h | h
  · simpa [Nat.mul_comm] using bound hs h
  · exact bound hr h

private theorem survival_bound {a b K : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ua : ¬a ∣ K) (ub : ¬b ∣ K) :
    a*b ≤ 3*((a-a.gcd K)*(b-b.gcd K)) := by
  obtain ⟨r,hr⟩ := Nat.gcd_dvd_left a K
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left b K
  have rd : r ∣ a := ⟨a.gcd K,hr.trans (Nat.mul_comm ..)⟩
  have sd : s ∣ b := ⟨b.gcd K,hs.trans (Nat.mul_comm ..)⟩
  have h := pair_survival (unseen ha ua (Nat.gcd_dvd_right ..) hr)
    (unseen hb ub (Nat.gcd_dvd_right ..) hs) ((cop.of_dvd_left rd).of_dvd_right sd)
  have cancel {a d r : ℕ} (h : a = d*r) : a-d=d*(r-1) := by
    rw [h,Nat.mul_sub,Nat.mul_one]
  rw [cancel hr,cancel hs]
  calc
    a*b = ((a.gcd K)*(b.gcd K))*(r*s) := by
      conv_lhs => rw [hr,hs]
      ac_rfl
    _ ≤ ((a.gcd K)*(b.gcd K))*(3*((r-1)*(s-1))) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

/-- Without coverage, at least one third of the original sample survives both
residual components. The positive dyadic tie correction is additional. -/
theorem strictly_below_two_thirds {e a b K : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b)
    (ua : ¬a ∣ K) (ub : ¬b ∣ K) : rate e a b K < 2/3 := by
  have hn := survival_bound ha hb cop ua ub
  have hq : (a:ℚ)*b ≤ 3*(((a-a.gcd K : ℕ):ℚ)*((b-b.gcd K : ℕ):ℚ)) := by exact_mod_cast hn
  have hab : 0 < (a:ℚ)*b := by positivity
  have delta : 0 < ((4:ℚ)^e+2)/(3*4^e) := by positivity
  unfold rate
  have h : (1/3:ℚ) < (((a-a.gcd K : ℕ):ℚ)*((b-b.gcd K : ℕ):ℚ)+
      ((4:ℚ)^e+2)/(3*4^e))/((a:ℚ)*b) := by
    apply (lt_div_iff₀ hab).2
    linarith
  linarith

/-- On nontrivial coprime residual groups with a common even kernel,
the three-quarter bound holds precisely at the covered budgets. -/
theorem three_quarters_iff {e a b K : ℕ} (he : 1≤e) (ha : 0<a) (hb : 0<b)
    (hab : 2 ≤ a*b) (cop : a.Coprime b) : 3/4 ≤ rate e a b K ↔ a ∣ K ∨ b ∣ K := by
  constructor
  · contrapose!
    rintro ⟨n1,n2⟩
    have h := strictly_below_two_thirds (e:=e) ha hb cop n1 n2
    linarith
  · intro cover
    have hz : ((a-a.gcd K : ℕ):ℚ)*((b-b.gcd K : ℕ):ℚ)=0 := by
      rcases cover with h | h
      · simp [Nat.gcd_eq_left h]
      · simp [Nat.gcd_eq_left h]
    have hp : (4:ℚ) ≤ 4^e := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<4) he)
    have pos : 0 < (4:ℚ)^e := by positivity
    have hden : 0 < (a:ℚ)*b := by positivity
    have habq : (2:ℚ) ≤ (a:ℚ)*b := by exact_mod_cast hab
    have d : ((4:ℚ)^e+2)/(3*4^e) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have d' : (((4:ℚ)^e+2)/(3*4^e))/((a:ℚ)*b) ≤ 1/4 := by
      apply (div_le_iff₀ hden).2
      linarith
    unfold rate
    rw [hz,zero_add]
    linarith

/-- The threshold classification on the original, uniformly sampled group
pairs, testing the literal sequence of dyadic and prime-power checkpoints. -/
theorem actual_probability_threshold (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (u s e h a b : ℕ) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hg : Nat.card G/(2^e*h)=a) (hb : Nat.card H/(2^e*h)=b)
    (hc : a.Coprime b) (steps : List ℕ) (hs : ∀ z ∈ steps, Stage.primePower z)
    (he : 1≤e) (hn : 2≤a*b) :
    let P := 1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} : ℚ)/Nat.card (G×H)
    (3/4 ≤ P ↔ a ∣ steps.prod ∨ b ∣ steps.prod) ∧
    ((¬a ∣ steps.prod) → (¬b ∣ steps.prod) → P < 2/3) := by
  have ha : 0<a := by
    by_contra! hzero
    have hz : a=0 := by omega
    simp [hz] at hn
  have hp : 0<b := by
    by_contra! hzero
    have hz : b=0 := by omega
    simp [hz] at hn
  dsimp only
  rw [FiniteBudgetLaw.success_probability G H u s e h a b hu ho hG hH hg hb hc steps hs]
  exact ⟨three_quarters_iff he ha hp hn hc, strictly_below_two_thirds ha hp hc⟩

end Antiprime.BudgetThreshold
