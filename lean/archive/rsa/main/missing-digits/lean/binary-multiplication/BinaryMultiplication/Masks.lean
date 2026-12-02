module

public import BinaryMultiplication.Radix

@[expose] public section

namespace BinaryMultiplication

/-- Each cell of the explicit, least-significant-first word is 0, 1, or blank. -/
abbrev Mask := List (Option Bool)

def agrees (cell : Option Bool) (bit : Bool) : Prop :=
  ∀ v, cell = some v → bit = v

@[simp] theorem agrees_some (bit v : Bool) : agrees (some v) bit ↔ bit = v := by
  simp [agrees]

@[simp] theorem agrees_none (bit : Bool) : agrees none bit := by simp [agrees]

def Fits (M : Mask) (v : ℕ) : Prop :=
  v < 2 ^ M.length ∧ ∀ i (hi : i < M.length), agrees M[i] (v.testBit i)

def tabulate (n : ℕ) (f : ℕ → Option Bool) : Mask := List.ofFn (fun i : Fin n => f i)

@[simp] theorem tabulate_length (n : ℕ) (f : ℕ → Option Bool) :
    (tabulate n f).length = n := by simp [tabulate]

theorem fits_tabulate {n v : ℕ} {f : ℕ → Option Bool} :
    Fits (tabulate n f) v ↔ v < 2^n ∧ ∀ i < n, agrees (f i) (v.testBit i) := by
  simp [Fits, tabulate]

/-- A canonical leading 1 and a low word of `h` cells. -/
def headed (h : ℕ) (f : ℕ → Option Bool) : Mask :=
  tabulate (h+1) (fun i => if i=h then some true else f i)

theorem fits_headed {h v : ℕ} {f : ℕ → Option Bool} :
    Fits (headed h f) v ↔
      2^h ≤ v ∧ v < 2^(h+1) ∧ ∀ i < h, agrees (f i) (v.testBit i) := by
  unfold headed
  rw [fits_tabulate]
  constructor
  · rintro ⟨hu, hc⟩
    have top := hc h (by omega)
    simp at top
    refine ⟨?_, hu, fun i hi => ?_⟩
    · by_contra! hl
      simp [Nat.testBit_lt_two_pow hl] at top
    · simpa [Nat.ne_of_lt hi] using hc i (by omega)
  · rintro ⟨hl, hu, hc⟩
    refine ⟨hu, fun i hi => ?_⟩
    by_cases he : i=h
    · subst i
      have hv : v = 2^h + (v-2^h) := by omega
      have hr : v-2^h < 2^h := by rw [pow_succ] at hu; omega
      simp only [eq_self, ite_true, agrees_some]
      rw [hv, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]
      rfl
    · simpa [he] using hc i (by omega)

theorem testBit_block {b n j t : ℕ} (ht : t < b) :
    (digit (2^b) n j).testBit t = n.testBit (b*j+t) := by
  simp [digit, ← pow_mul, Nat.testBit_div_two_pow, ht, Nat.add_comm]

theorem eq_of_low_bits {b x y : ℕ} (hx : x < 2^b) (hy : y < 2^b)
    (h : ∀ i < b, x.testBit i = y.testBit i) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · exact h i hi
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show b ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hb), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hb)]

theorem fits_headed_blocks {b n v : ℕ} (hb : 0 < b) (f : ℕ → ℕ → Option Bool) :
    Fits (headed (b*n) (fun k => f (k/b) (k%b))) v ↔
      2^(b*n) ≤ v ∧ v < 2^(b*n+1) ∧
      ∀ j < n, ∀ t < b, agrees (f j t) ((digit (2^b) v j).testBit t) := by
  rw [fits_headed]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h j hj t ht
    have hpos : b*j+t < b*n := by
      have := Nat.mul_le_mul_left b (show j+1 ≤ n by omega)
      rw [Nat.mul_succ] at this; omega
    have eqd : (b*j+t)/b = j := by simp [Nat.mul_add_div hb, Nat.div_eq_of_lt ht]
    have eqm : (b*j+t)%b = t := by simp [Nat.mod_eq_of_lt ht]
    simpa only [eqd, eqm, testBit_block ht] using h (b*j+t) hpos
  · intro h k hk
    have hj : k/b < n := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk)
    have ht := Nat.mod_lt k hb
    have he : b*(k/b)+k%b = k := by simpa [Nat.add_comm] using Nat.mod_add_div k b
    simpa only [testBit_block ht, he] using h _ hj _ ht

theorem digit_congr_low {b h u v j : ℕ} (_hb : 0 < b) (hj : b*(j+1) ≤ h)
    (he : u % 2^h = v % 2^h) : digit (2^b) u j = digit (2^b) v j := by
  apply eq_of_low_bits (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro t ht
  have hh : b*j+t < h := by rw [Nat.mul_succ] at hj; omega
  have e := congrArg (fun w : ℕ => w.testBit (b*j+t)) he
  change (digit (2^b) u j).testBit t = (digit (2^b) v j).testBit t
  rw [testBit_block ht, testBit_block ht]
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true hh, Bool.true_and] using e

end BinaryMultiplication
