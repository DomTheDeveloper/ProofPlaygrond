import SumExponent

/-! Exact period for simultaneous unit measurements of a hidden prime sum. -/
namespace Antiprime.SumExponent

/-- The period of a vector of powers is the lcm of the component orders. -/
noncomputable def period {G : Type*} [Group G] : List G → ℕ
  | [] => 1
  | g :: gs => (orderOf g).lcm (period gs)

theorem simultaneous_modEq_iff {G : Type*} [Group G] (gs : List G) (j k : ℕ) :
    (∀ g ∈ gs, j ≡ k [MOD orderOf g]) ↔ j ≡ k [MOD period gs] := by
  induction gs with
  | nil => simp [period,Nat.modEq_one]
  | cons g gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ih, period]
    exact ⟨fun h => Nat.mod_lcm h.1 h.2,fun h =>
      ⟨h.of_dvd (Nat.dvd_lcm_left ..),h.of_dvd (Nat.dvd_lcm_right ..)⟩⟩

theorem all_collisions_iff {p q lo k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (gs : List (ZMod (p*q))ˣ) (hk : lo+k=p+q) (i B t : ℕ) :
    (∀ g ∈ gs, g^(lo+i)=g^(p*q+1)*(g^(B*t))⁻¹) ↔ i+B*t ≡ k [MOD period gs] := by
  simp only [baby_giant_iff hp hq hne _ hk]
  exact simultaneous_modEq_iff ..

theorem simultaneous_identity_iff {G : Type*} [Group G] (gs : List G) (t : ℕ) :
    (∀ g ∈ gs, g^t=1) ↔ period gs ∣ t := by
  have eq := simultaneous_modEq_iff gs t 0
  simpa only [Nat.modEq_zero_iff_dvd,orderOf_dvd_iff_pow_eq_one] using eq

theorem period_pos {G : Type*} [Group G] [Finite G] (gs : List G) : 0<period gs := by
  induction gs with
  | nil => simp [period]
  | cons g gs ih => exact Nat.lcm_pos (orderOf_pos g) ih

/-- An exact, publicly verifiable lower-bound criterion. The characterization
does not assume that the orders of individual units are supplied. -/
theorem period_covers_iff {G : Type*} [Group G] [Finite G] (gs : List G) (W : ℕ) :
    W ≤ period gs ↔ ∀ t, 0<t → t<W → ∃ g ∈ gs, g^t≠1 := by
  classical
  constructor
  · intro hw t ht htW
    by_contra! hall
    have hdiv := (simultaneous_identity_iff gs t).mp hall
    have hle := Nat.le_of_dvd ht hdiv
    omega
  · intro hs
    by_contra! hW
    obtain ⟨g,hg,hn⟩ := hs (period gs) (period_pos gs) hW
    exact hn ((simultaneous_identity_iff gs (period gs)).mpr dvd_rfl g hg)

theorem simultaneous_unique {p q lo k i B t W : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (gs : List (ZMod (p*q))ˣ) (hk : lo+k=p+q)
    (hkW : k<W) (hjW : i+B*t<W) (hW : W≤period gs)
    (hit : ∀ g ∈ gs, g^(lo+i)=g^(p*q+1)*(g^(B*t))⁻¹) : i+B*t=k :=
  ((all_collisions_iff hp hq hne gs hk i B t).mp hit).eq_of_lt_of_lt
    (hjW.trans_le hW) (hkW.trans_le hW)

end Antiprime.SumExponent
