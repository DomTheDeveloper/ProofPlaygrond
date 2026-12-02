import PrimeHeight
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! A unitary divisor-balance obstruction for one odd square. Dom the Developer. -/

namespace UnitaryHeightObstruction

structure Height where
  weight : ℕ → ℕ
  mul : ∀ {x y}, 0 < x → 0 < y → weight (x*y) = weight x + weight y
  two : weight 2 = 1
  succPrime : ∀ {p : ℕ}, p.Prime → p ≠ 2 → weight p = weight (p+1)
  lower : ∀ n, n ≤ 2 ^ weight n

/-- The concrete completely additive prime height. -/
def defantHeight : Height where
  weight := UnitaryPrimeHeight.weight
  mul := UnitaryPrimeHeight.weight_mul
  two := UnitaryPrimeHeight.weight_two
  succPrime := UnitaryPrimeHeight.weight_prime_succ
  lower := UnitaryPrimeHeight.le_two_pow_weight

namespace Height

theorem powTwo (h : Height) (t : ℕ) : h.weight (2^t) = t := by
  induction t with
  | zero =>
    have h' := h.mul (x:=1) (y:=2) (by decide) (by decide)
    simp only [one_mul] at h'
    simp only [pow_zero]
    omega
  | succ t ih =>
    rw [pow_succ, h.mul (by positivity) (by decide), ih, h.two]

theorem five (h : Height) : h.weight 5 = 3 := by
  have h₁ := h.succPrime (p:=5) (by decide) (by decide)
  have h₂ := h.succPrime (p:=3) (by decide) (by decide)
  have h₃ := h.mul (x:=2) (y:=3) (by decide) (by decide)
  have h₄ := h.powTwo 2
  norm_num at h₁ h₂ h₃ h₄
  have h₅ := h.two
  omega

theorem even_succ (h : Height) (a : ℕ) : a < h.weight (2^a+1) := by
  by_contra! hf
  have h₀ := Nat.pow_le_pow_right (n:=2) (by decide) hf
  have h₁ := h.lower (2^a+1)
  omega

theorem square_rise (h : Height) {q t : ℕ} (hq : q.Prime) (h7 : 7 ≤ q)
    (ht : q+1 = 2^t) (hd : 5 ∣ q^2+1) : 2 * h.weight q < h.weight (q^2+1) := by
  obtain ⟨s, hs⟩ := hd
  have hsp : 0 < s := by nlinarith
  have hqweight := h.succPrime hq (by omega)
  rw [ht, h.powTwo] at hqweight
  have hW := h.mul (x:=5) (y:=s) (by decide) hsp
  rw [h.five, ← hs] at hW
  by_contra! hbad
  have hbad' : 3 + h.weight s ≤ t+t := by omega
  have hle := Nat.pow_le_pow_right (n:=2) (by decide) hbad'
  rw [pow_add, pow_add, ← ht] at hle
  have htiny := h.lower s
  have hcrit : 5*(q+1)^2 < 8*(q^2+1) := by nlinarith [Nat.mul_le_mul_right q h7]
  norm_num at hle
  nlinarith

theorem five_divides_succ_square {q t : ℕ} (ht : q+1 = 2^t) (hm : t%4 = 3) :
    5 ∣ q^2+1 := by
  have hpow : 2^t ≡ 3 [MOD 5] := by
    have e : t = 4*(t/4)+3 := by omega
    rw [e, pow_add, pow_mul]
    have h₁ : 2^4 ≡ 1 [MOD 5] := by decide
    have h₂ := (h₁.pow (t/4)).mul_right (2^3)
    exact (show (2 ^ 4) ^ (t / 4) * 2 ^ 3 ≡ 8 [MOD 5] from by simpa using h₂).trans (by decide)
  change 2^t % 5 = 3 at hpow
  have hqmod : q % 5 = 2 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hqmod]

private theorem neutral_list (h : Height) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime ∧ p ≠ 2) :
    h.weight ((ps.map (·+1)).prod) = h.weight ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := hp p (by simp)
    have ht : ∀ q ∈ ps, q.Prime ∧ q ≠ 2 := fun q hq => hp q (by simp [hq])
    have h₃ : 0 < ps.prod := List.prod_pos (fun q hq => (ht q hq).1.pos)
    have h₄ : 0 < (ps.map (·+1)).prod := by
      apply List.prod_pos
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      omega
    simp only [List.map_cons, List.prod_cons]
    rw [h.mul (by omega) h₄, h.mul h₁.pos h₃, ih ht, h.succPrime h₁ h₂]

/-- No balanced component list has a single repeated odd base q with
exponent two, where q+1 = 2^t and t is 3 modulo 4. -/
theorem no_single_mersenne_square (h : Height) {a q t : ℕ} (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime ∧ p ≠ 2) (hq : q.Prime) (h7 : 7 ≤ q)
    (ht : q+1 = 2^t) (hm : t%4 = 3) :
    (2^a+1)*(q^2+1)*(ps.map (·+1)).prod ≠ 2 * 2^a * q^2 * ps.prod := by
  intro eqn
  have hA : 0 < ps.prod := List.prod_pos (fun p h => (hp p h).1.pos)
  have hB : 0 < (ps.map (·+1)).prod := by
    apply List.prod_pos
    intro p hp'
    rcases List.mem_map.mp hp' with ⟨r, _, rfl⟩
    omega
  have he := congrArg h.weight eqn
  simp only [h.mul (by positivity : 0 < (2^a+1)*(q^2+1)) hB,
    h.mul (by positivity : 0 < 2^a+1) (by positivity : 0 < q^2+1),
    h.mul (by positivity : 0 < 2*2^a*q^2) hA,
    h.mul (by positivity : 0 < 2*2^a) (by positivity : 0 < q^2),
    h.mul (by decide : 0 < 2) (by positivity : 0 < 2^a),
    h.powTwo, h.two, h.neutral_list ps hp] at he
  have hsq : h.weight (q^2) = h.weight q + h.weight q := by
    rw [pow_two, h.mul hq.pos hq.pos]
  have heven := h.even_succ a
  have hrise := h.square_rise hq h7 ht (five_divides_succ_square ht hm)
  omega

/-- Odd integers larger than one have strict height slack by parity. -/
theorem odd_strict (h : Height) {u : ℕ} (hu : 1 < u) (ho : Odd u) :
    u+1 ≤ 2^(h.weight u) := by
  have h₁ := h.lower u
  have hp : h.weight u ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at h₁
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [hk, pow_succ] at h₁ ⊢
  obtain ⟨m, hm⟩ := ho
  omega

theorem odd_composite_slack (h : Height) {u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hou : Odd u) (hov : Odd v) :
    u*v+u+v+1 ≤ 2^(h.weight (u*v)) := by
  rw [h.mul (by omega) (by omega), pow_add]
  calc
    _ = (u+1)*(v+1) := by ring
    _ ≤ _ := Nat.mul_le_mul (h.odd_strict hu hou) (h.odd_strict hv hov)

/-- A sufficiently small additive height gap rules out an odd factorization. -/
theorem no_odd_factors_of_small_slack (h : Height) {q d : ℕ} (hgap : 2^(h.weight q) ≤ q+d)
    (hd : d^2 ≤ 4*q) :
    ¬ ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Odd u ∧ Odd v ∧ q = u*v := by
  rintro ⟨u,v,hu,hv,hou,hov,rfl⟩
  have hs := h.odd_composite_slack hu hv hou hov
  have hlow : u+v+1 ≤ d := by omega
  have hsq := Nat.mul_le_mul hlow hlow
  rcases le_total u v with huv | hvu
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
    nlinarith [Nat.zero_le (w*w)]
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hvu
    nlinarith [Nat.zero_le (w*w)]

theorem prime_of_small_slack (h : Height) {q d : ℕ} (hq : 2 ≤ q) (ho : Odd q)
    (hgap : 2^(h.weight q) ≤ q+d) (hd : d^2 ≤ 4*q) : q.Prime := by
  by_contra hn
  obtain ⟨u,v,hu,hv,he⟩ := (Nat.not_prime_iff_exists_mul_eq hq).mp hn
  have h₁ : 1 < u := by
    by_contra! hl
    interval_cases u <;> simp_all
  have h₂ : 1 < v := by
    by_contra! hl
    interval_cases v <;> simp_all
  have hod := Nat.odd_mul.mp (he.symm ▸ ho : Odd (u*v))
  exact h.no_odd_factors_of_small_slack hgap hd ⟨u,v,h₁,h₂,hod.1,hod.2,he.symm⟩

end Height
end UnitaryHeightObstruction
