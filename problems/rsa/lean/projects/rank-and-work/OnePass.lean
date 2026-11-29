module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Recovery of both primes from one first moment of the bounded proper divisors.
The evaluator may compute with local weights in Z/(m*m), using any m large enough. -/

@[expose] public section

namespace OnePass

open Finset

def eligible (n B : ℕ) := n.divisors.filter (fun d => 1 < d ∧ d < B)

theorem proper_prime_product {p q d : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : d ∣ p*q) (h1 : d ≠ 1) (hN : d ≠ p*q) : d = p ∨ d = q := by
  by_cases h : p ∣ d
  · obtain ⟨e, rfl⟩ := h
    have he : e ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    rcases (Nat.dvd_prime hq).mp he with rfl | rfl
    · simp
    · exact False.elim (hN rfl)
  · exact Or.inr (((Nat.dvd_prime hq).mp
      ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)).resolve_left h1)

theorem eligible_eq {p q B : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpB : p < B) (hBN : B ≤ p*q) :
    eligible (p*q) B = if q < B then {p,q} else {p} := by
  have hn := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  ext d
  simp only [eligible, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,h1,hB⟩
    have hg := proper_prime_product hp hq hd (by omega) (by omega)
    split_ifs with h
    · simpa using hg
    · simp only [mem_singleton]
      rcases hg with he | he
      · exact he
      · omega
  · intro hd
    by_cases hqB : q < B
    · rw [ite_eq_left hqB,mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨⟨dvd_mul_right _ _,hn⟩,hp.one_lt,hpB⟩
      · exact ⟨⟨dvd_mul_left _ _,hn⟩,hq.one_lt,hqB⟩
    · rw [ite_eq_right hqB,mem_singleton] at hd
      subst d
      exact ⟨⟨dvd_mul_right _ _,hn⟩,hp.one_lt,hpB⟩

theorem mark_mul (m a b : ℕ) :
    (1+m*a)*(1+m*b) ≡ 1+m*(a+b) [MOD m*m] := by
  show ((1+m*a)*(1+m*b))%(m*m) = (1+m*(a+b))%(m*m)
  rw [show (1+m*a)*(1+m*b) = (1+m*(a+b)) + (m*m)*(a*b) by ring,
      Nat.add_mul_mod_self_left]

theorem mark_list (m : ℕ) (a : List ℕ) :
    (a.map (fun x => 1+m*x)).prod ≡ 1+m*a.sum [MOD m*m] := by
  induction a with
  | nil => simp; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (ih.mul_left (1+m*x)).trans (mark_mul m x xs.sum)

theorem moment (m : ℕ) (s : Finset ℕ) :
    ∑ d ∈ s, (1+m*d) = s.card + m*∑ d ∈ s, d := by
  rw [sum_add_distrib, ← mul_sum]
  simp

theorem unpack (m c a : ℕ) (hc : c<m) (ha : a<m) :
    ((c+m*a)%(m*m))%m = c ∧ ((c+m*a)%(m*m))/m = a := by
  have hp : 0<m := by omega
  have hbound : c+m*a<m*m := by
    calc c+m*a < m+m*a := Nat.add_lt_add_right hc _
         _ = m*(a+1) := by ring
         _ ≤ m*m := Nat.mul_le_mul_left _ ha
  rw [Nat.mod_eq_of_lt hbound,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc,zero_add]
  exact ⟨rfl,rfl⟩

def decode (n c a : ℕ) := if c=1 then a else (a-Nat.sqrt (a^2-4*n))/2

theorem two_roots {p q : ℕ} (hle : p≤q) : decode (p*q) 2 (p+q) = p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hle
  have h : (p+(p+t))^2 = t^2+4*(p*(p+t)) := by ring
  simp only [decode,show (2:ℕ) ≠ 1 by decide,ite_false,h,Nat.add_sub_cancel,Nat.sqrt_eq']
  omega

theorem recover {p q B : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hle : p≤q)
    (hpB : p<B) (hBN : B≤p*q) :
    let s := eligible (p*q) B
    decode (p*q) s.card (∑ d ∈ s, d) = p := by
  dsimp only
  rw [eligible_eq hp hq hpB hBN]
  split_ifs with h
  · by_cases he : p=q
    · subst q; simp [decode]
    · simpa [he] using (two_roots hle)
  · simp [decode]

/-- The residue of the single marked sum is sufficient to recover the smaller prime. -/
theorem packed_recovers {p q B m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hle : p≤q)
    (hpB : p<B) (hBN : B≤p*q) (hm : 2*B≤m) :
    let s := eligible (p*q) B
    let r := (∑ d ∈ s, (1+m*d)) % (m*m)
    decode (p*q) (r%m) (r/m) = p := by
  dsimp only
  let s := eligible (p*q) B
  have hs : s.card < m ∧ (∑ d ∈ s, d)<m := by
    have h1 := hp.one_lt
    change (eligible (p*q) B).card < m ∧ (∑ d ∈ eligible (p*q) B, d) < m
    rw [eligible_eq hp hq hpB hBN]
    split_ifs with h
    · by_cases he : p=q
      · subst q; simp; omega
      · simp [he]; omega
    · simp; omega
  change decode _ (((∑ d ∈ s, (1+m*d))%(m*m))%m) (((∑ d ∈ s, (1+m*d))%(m*m))/m) = _
  rw [moment m s, (unpack m _ _ hs.1 hs.2).1, (unpack m _ _ hs.1 hs.2).2]
  exact recover hp hq hle hpB hBN

/-- Products of consecutive odd candidates, with the start expressed as an index. -/
def block (start len : ℕ) := ∏ j ∈ range len, (2*(start+j)+1)

theorem double_samples (m i : ℕ) :
    block (i*(2*m)) (2*m) = block ((2*i)*m) m * block ((2*i+1)*m) m := by
  unfold block
  conv_lhs => arg 1; rw [show 2*m=m+m by omega]
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro j _
    ring
  · apply prod_congr rfl
    intro j _
    ring

/-- The m by m table of odd candidates covers every odd number below 2m². -/
theorem covers_odd (m d : ℕ) (hm : 0<m) (hodd : d%2=1) (hd : d<2*(m*m)) :
    ∃ i<m, ∃ j<m, 2*(i*m+j)+1=d := by
  refine ⟨(d/2)/m, ?_, (d/2)%m, Nat.mod_lt _ hm, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hm,Nat.div_lt_iff_lt_mul (by decide : 0<2)]
    simpa [Nat.mul_comm 2] using hd
  · have ha := Nat.mod_add_div (d/2) m
    have hb := Nat.mod_add_div d 2
    rw [Nat.mul_comm ((d/2)/m) m]
    omega

theorem factor_in_block {p N m i j : ℕ} (hj : j<m) (h : 2*(i*m+j)+1=p) (hp : p∣N) :
    p ∣ Nat.gcd (block (i*m) m) N := by
  apply Nat.dvd_gcd _ hp
  rw [← h]
  exact Finset.dvd_prod_of_mem (fun a => 2*(i*m+a)+1) (mem_range.mpr hj)

/-- The total collision-search budget over r doubling stages is linear in the last scale. -/
theorem stage_budget (budget r : ℕ) :
    (∑ i ∈ range r, budget*2^i) + budget = budget * 2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, Nat.add_right_comm _ _ budget, ih, pow_succ]
    ring

/-- For a ceiling square root r this bounds the number of increments up to the
Fermat midpoint: p+q-2r is twice the number of increments. -/
theorem gap_budget (p q r : ℤ) (h : p*q≤r^2) :
    4*r*(p+q-2*r) ≤ (q-p)^2 := by
  nlinarith [sq_nonneg (p+q-2*r)]

theorem gap_hit (p h : ℕ) : (p+h)^2 = p*(p+2*h)+h^2 := by ring

/-- Bound the number of step-two increments for any pair of scaled factors. -/
theorem multiplier_budget (P Q x : ℤ) (h : 4*P*Q≤x^2) :
    2*x*(P+Q-x) ≤ (Q-P)^2 := by
  nlinarith [sq_nonneg (P+Q-x)]

theorem multiplier_hit (a b p q : ℤ) :
    (a*p+b*q)^2-4*(a*b)*(p*q) = (a*p-b*q)^2 := by ring

#print axioms multiplier_budget
#print axioms multiplier_hit
#print axioms gap_budget
#print axioms gap_hit
#print axioms packed_recovers
#print axioms double_samples
#print axioms covers_odd
#print axioms factor_in_block
#print axioms stage_budget
#print axioms mark_list
#print axioms unpack
#print axioms recover

end OnePass
