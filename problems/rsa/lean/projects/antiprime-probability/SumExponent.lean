import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! A publicly computable power represents the hidden prime sum. A search on
a certified interval finds all matching offsets modulo the unit's order. -/
namespace Antiprime.SumExponent

theorem sum_plus_totient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    (p+q)+(p*q).totient = p*q+1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),Nat.totient_prime hp,Nat.totient_prime hq]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hp.one_le
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq.one_le
  rw [hu,hv]
  simp
  ring

/-- The unit, modulus and exponent at the right are public. -/
theorem sum_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (g : (ZMod (p*q))ˣ) : g^(p+q)=g^(p*q+1) := by
  let : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have euler : g^(p*q).totient = 1 := by
    rw [← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  rw [← sum_plus_totient hp hq hne,pow_add g (p+q) (p*q).totient,euler,mul_one]

/-- Index pair (i,t) means offset i+B*t from lo. All algebraic collisions,
including those with an incorrect offset, obey this exact criterion. -/
theorem baby_giant_iff {p q lo k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (g : (ZMod (p*q))ˣ) (hk : lo+k=p+q) (i B t : ℕ) :
    g^(lo+i) = g^(p*q+1)*(g^(B*t))⁻¹ ↔ i+B*t ≡ k [MOD orderOf g] := by
  rw [eq_mul_inv_iff_mul_eq, ← pow_add, ← sum_power hp hq hne g, ← hk, Nat.add_assoc,
    pow_eq_pow_iff_modEq]
  exact Nat.ModEq.add_iff_left Nat.ModEq.rfl

/-- Standard quotient/remainder selects a row and column for every offset
in a B-by-C rectangle, including a final partially used column if needed. -/
theorem cover_grid {j B C : ℕ} (hB : 0<B) (hj : j<B*C) :
    j%B<B ∧ j/B<C ∧ j%B+B*(j/B)=j := by
  refine ⟨Nat.mod_lt j hB, (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [Nat.mul_comm B C] using hj), ?_⟩
  exact Nat.mod_add_div ..

theorem hidden_collision {p q lo k B C : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (g : (ZMod (p*q))ˣ) (hk : lo+k=p+q) (hB : 0<B) (hw : k<B*C) :
    ∃ i<B, ∃ t<C, i+B*t=k ∧ g^(lo+i)=g^(p*q+1)*(g^(B*t))⁻¹ := by
  obtain ⟨hi,ht,he⟩ := cover_grid hB hw
  refine ⟨k%B,hi,k/B,ht,he,(baby_giant_iff hp hq hne g hk ..).mpr ?_⟩
  rw [he]

/-- Every collision in a window of length at most the order identifies the
exact offset when the hidden offset is also in that window. -/
theorem recover_unique_offset {p q lo k i B t W : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (g : (ZMod (p*q))ˣ) (hk : lo+k=p+q)
    (hkW : k<W) (hjW : i+B*t<W) (hW : W≤orderOf g)
    (hit : g^(lo+i)=g^(p*q+1)*(g^(B*t))⁻¹) : i+B*t=k :=
  ((baby_giant_iff hp hq hne g hk i B t).mp hit).eq_of_lt_of_lt
    (hjW.trans_le hW) (hkW.trans_le hW)

end Antiprime.SumExponent
