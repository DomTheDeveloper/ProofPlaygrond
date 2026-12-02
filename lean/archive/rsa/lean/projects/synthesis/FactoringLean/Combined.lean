import FactoringLean.Families
import FactoringLean.Existence
import FactoringLean.Search

namespace FactoringLean

/-- An exact direction bit for comparing the hidden ratio with a public rational number. -/
theorem ratio_branch {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2<q)
    (hpq : q<p) (hbal : p<2*q) (hb : 0<b) (hba : b≤a) :
    direction (p*q) (Nat.sqrt (p*q*b/a)) = true ↔ a*q ≤ b*p := by
  have ha : 0<a := by omega
  have hmul : p*q*b ≤ p*q*a := Nat.mul_le_mul_left _ hba
  have ht : p*q*b/a ≤ p*q := le_trans (Nat.div_le_div_right hmul) (Nat.mul_div_cancel _ ha).le
  rw [balanced_direction hp hq hq2 hpq hbal (Nat.sqrt_le_sqrt ht),Nat.le_sqrt,Nat.le_div_iff_mul_le ha]
  have he : q*q*a=q*(a*q) := by ring
  have he' : p*q*b=q*(b*p) := by ring
  rw [he,he',Nat.mul_le_mul_left_iff hq.pos]

namespace Lehman

/-- The public sixth-root parameter is computed by bisection in the bit length. -/
def windowQ (N : ℕ) : ℕ :=
  (Search.bisect (fun t => decide (N < (2*t)^6)) 0 (Nat.clog 2 (N+2))).point-1

theorem windowQ_spec (N : ℕ) : (2*windowQ N)^6≤N ∧ N<(2*(windowQ N+1))^6 := by
  let pred := fun t : ℕ => (2*t)^6≤N
  let z := Nat.findGreatest pred N
  have hz : pred z := Nat.findGreatest_spec (Nat.zero_le N) (show pred 0 by simp [pred])
  have he (t : ℕ) : pred t ↔ t ≤ z := by
    constructor
    · intro h
      have ht : t≤(2*t)^6 := le_trans (by omega : t≤2*t) (Nat.le_self_pow (by decide) _)
      exact Nat.le_findGreatest (le_trans ht h) h
    · intro h
      exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) _) hz
  let ask := fun t : ℕ => decide (N<(2*t)^6)
  have hband : Search.WithinBand ask (z+1) 0 := by
    intro t
    have h := he t
    simp only [ask,decide_eq_true_eq,decide_eq_false_iff_not,Nat.add_zero,not_lt]
    dsimp [pred] at h
    omega
  have hbound : N+2≤2^(Nat.clog 2 (N+2)) := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hzN : z≤N := Nat.findGreatest_le _
  have hr := Search.bisect_error hband 0 (Nat.clog 2 (N+2)) (by omega) (by omega)
  have heq : windowQ N=z := by unfold windowQ; change (Search.bisect ask ..).point-1=z; omega
  rw [heq]
  exact ⟨hz,lt_of_not_ge (fun h => by have := (he (z+1)).1 h; omega)⟩

/-- All the hypotheses now refer to the public cutoff computed directly from N. -/
theorem public_window_theorem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q<p)
    (hb : p<2*q) (hn : 64≤p*q) :
    let Q := windowQ (p*q)
    (∃ k, Hit (p*q) Q k) ∧ (primitives p q Q).card ≤ 4 ∧
      ∀ k, Hit (p*q) Q k ↔ ∃ z ∈ primitives p q Q, ∃ t : ℕ,
        0<t ∧ t≤extent p q Q z ∧ k=z.1*z.2*t^2 := by
  have hs := windowQ_spec (p*q)
  have hQ : 0<windowQ (p*q) := by
    by_contra! h
    rw [Nat.le_zero.mp h] at hs
    norm_num at hs
    omega
  exact ⟨guaranteed_hit hq.pos hpq hb hQ,four_families hp hq hpq.ne.symm hQ hs.1⟩

end Lehman
end FactoringLean
