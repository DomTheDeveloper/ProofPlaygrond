import Research.PrimeBitCompletion

/-!
# Decoding three known single-bit erasures

By Dom the Developer.

The inputs are the two factor views, the product view, and the three missing
bit positions. Each factor view has two completions. The decoder checks the
four pairs using divisibility by 2 and 3, order, size and the visible product.
-/

namespace Research.BitCompletionDecoder

open Research.PrimeBitCompletion

/-- Units modulo six greater than one include every prime above three. -/
def Eligible (n : Nat) : Prop := 1 < n ∧ n % 2 = 1 ∧ n % 3 ≠ 0

instance (n : Nat) : Decidable (Eligible n) := by unfold Eligible; infer_instance

theorem odd_power_gap_coprime {a b k : Nat} (ha : a % 2 = 1) (hg : PowerGap k a b) :
    Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro d hd hda hdb
  have hd2 := hd.two_le
  have hne : d ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hda
    omega
  exact common_prime_excludes_gap hd (by omega) hda hdb k hg

theorem eligible_common_excludes_gap {a b m j : Nat} (hm : Eligible m)
    (ha : m ∣ a) (hb : m ∣ b) : ¬ PowerGap j a b := by
  obtain ⟨hm1, hmod, _⟩ := hm
  obtain ⟨d, hd, hdm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hne : d ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hdm
    omega
  have := hd.two_le
  exact common_prime_excludes_gap hd (by omega) (Nat.dvd_trans hdm ha) (Nat.dvd_trans hdm hb) j

theorem eligible_double_gap_mod_three {p q r s k l : Nat}
    (hp : Eligible p) (hq : Eligible q) (hr : Eligible r) (hs : Eligible s)
    (hpr : PowerGap k p r) (hqs : PowerGap l q s) :
    (p * q) % 3 = (r * s) % 3 := by
  have residues {a b i : Nat} (ha : Eligible a) (hb : Eligible b) (hg : PowerGap i a b) :
      (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) := by
    have := ha.2.2
    have := hb.2.2
    have := power_gap_changes_mod_three hg
    omega
  rw [Nat.mul_mod p q, Nat.mul_mod r s]
  rcases residues hp hr hpr with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases residues hq hs hqs with ⟨c,d⟩ | ⟨c,d⟩ <;> rw [a,b,c,d]

theorem eligible_unique {p q r s k l j : Nat}
    (hp : Eligible p) (hq : Eligible q) (hr : Eligible r) (hs : Eligible s)
    (hqp : q < p) (hsr : s < r)
    (hpr : p = r ∨ PowerGap k p r) (hqs : q = s ∨ PowerGap l q s)
    (hN : p * q = r * s ∨ PowerGap j (p * q) (r * s)) : p = r ∧ q = s := by
  rcases hpr with rfl | hpr
  · have he := hN.resolve_right (eligible_common_excludes_gap hp (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
    exact ⟨rfl, Nat.mul_left_cancel (by have := hp.1; omega) he⟩
  rcases hqs with rfl | hqs
  · have he := hN.resolve_right (eligible_common_excludes_gap hq (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))
    exact ⟨Nat.mul_right_cancel (by have := hq.1; omega) he, rfl⟩
  have he := hN.resolve_right (fun h => power_gap_changes_mod_three h
    (eligible_double_gap_mod_three hp hq hr hs hpr hqs))
  have hc := odd_power_gap_coprime hp.2.1 hpr
  have hc' := odd_power_gap_coprime hq.2.1 hqs
  have hps : p ∣ s := hc.dvd_of_dvd_mul_left (he ▸ Nat.dvd_mul_right p q)
  have hsp : s ∣ p := hc'.symm.dvd_of_dvd_mul_right (he.symm ▸ Nat.dvd_mul_left s r)
  have hsr' : r ∣ q := hc.symm.dvd_of_dvd_mul_left (he.symm ▸ Nat.dvd_mul_right r s)
  have hqr : q ∣ r := hc'.dvd_of_dvd_mul_right (he ▸ Nat.dvd_mul_left q p)
  have := Nat.dvd_antisymm hps hsp
  have := Nat.dvd_antisymm hsr' hqr
  omega

/-- Complete the missing bit with a zero. -/
def low (k : Nat) (v : Nat × Nat) := v.1 + 2 ^ k * (2 * v.2)

theorem low_cases (k a : Nat) :
    a = low k (visible k a) ∨ a = low k (visible k a) + 2 ^ k := by
  have h := Nat.mod_add_div a (2 ^ k)
  have hq : a / 2 ^ k = 2 * ((a / 2 ^ k) / 2) ∨
      a / 2 ^ k = 2 * ((a / 2 ^ k) / 2) + 1 := by omega
  unfold low visible
  dsimp only
  rcases hq with he | he
  · conv at h => lhs; rhs; rhs; rw [he]
    exact Or.inl h.symm
  · conv at h => lhs; rhs; rhs; rw [he]
    rw [Nat.mul_succ] at h
    exact Or.inr (by omega)

def candidates (k l : Nat) (v w : Nat × Nat) : List (Nat × Nat) :=
  let a := low k v
  let b := low l w
  [(a, b), (a, b + 2 ^ l), (a + 2 ^ k, b), (a + 2 ^ k, b + 2 ^ l)]

theorem four_candidates (k l : Nat) (v w : Nat × Nat) :
    (candidates k l v w).length = 4 := rfl

theorem mem_candidates (k l p q : Nat) :
    (p, q) ∈ candidates k l (visible k p) (visible l q) := by
  rcases low_cases k p with h₁ | h₁ <;> rcases low_cases l q with h₂ | h₂ <;>
    simp only [candidates, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> tauto

def accept (k l j : Nat) (v w prod : Nat × Nat) (z : Nat × Nat) : Bool :=
  decide (Eligible z.1 ∧ Eligible z.2 ∧ z.2 < z.1 ∧
    visible k z.1 = v ∧ visible l z.2 = w ∧ visible j (z.1 * z.2) = prod)

def decode (k l j : Nat) (v w prod : Nat × Nat) : Option (Nat × Nat) :=
  (candidates k l v w).find? (accept k l j v w prod)

theorem decode_correct {p q k l j : Nat} (hp : Eligible p) (hq : Eligible q) (hqp : q < p) :
    decode k l j (visible k p) (visible l q) (visible j (p * q)) = some (p, q) := by
  let v := visible k p
  let w := visible l q
  let prod := visible j (p * q)
  let check := accept k l j v w prod
  change (candidates k l v w).find? check = some (p,q)
  have hpq : check (p,q) = true := by simp [check, accept, hp, hq, hqp, v, w, prod]
  cases hg : (candidates k l v w).find? check with
  | none => exact False.elim ((List.find?_eq_none.mp hg _ (mem_candidates k l p q)) hpq)
  | some z =>
    obtain ⟨r,s⟩ := z
    have hacc := List.find?_some hg
    change decide _ = true at hacc
    obtain ⟨hr, hs, hsr, hpr, hqs, hN⟩ := of_decide_eq_true hacc
    obtain ⟨rfl,rfl⟩ := eligible_unique hr hs hp hq hsr hqp
      (visible_eq_cases hpr) (visible_eq_cases hqs) (visible_eq_cases hN)
    rfl

theorem eligible_of_prime {p : Nat} (hp : p.Prime) (h : 3 < p) : Eligible p :=
  ⟨by omega, hp.eq_two_or_odd.resolve_left (by omega), prime_mod_three_nonzero hp h⟩

theorem decode_prime_pair {p q k l j : Nat} (hp : p.Prime) (hq : q.Prime)
    (hq3 : 3 < q) (hqp : q < p) :
    decode k l j (visible k p) (visible l q) (visible j (p * q)) = some (p, q) :=
  decode_correct (eligible_of_prime hp (by omega)) (eligible_of_prime hq hq3) hqp

#print axioms odd_power_gap_coprime
#print axioms eligible_common_excludes_gap
#print axioms eligible_double_gap_mod_three
#print axioms eligible_unique
#print axioms low_cases
#print axioms four_candidates
#print axioms mem_candidates
#print axioms decode_correct
#print axioms eligible_of_prime
#print axioms decode_prime_pair

end Research.BitCompletionDecoder
