module

public import BinaryMultiplication.Construction

@[expose] public section

namespace BinaryMultiplication

def selectorCell (r j t : ℕ) : Option Bool :=
  if j < r ∧ t = 0 then none else some false

def factorMask (m r : ℕ) : Mask :=
  headed (height m r) (fun k => selectorCell r (k / width r) (k % width r))

def productCell (m r j t : ℕ) : Option Bool :=
  if j < span m r ∧ j % stride r = r then some ((1:ℕ).testBit t) else none

def productMask (m r : ℕ) : Mask :=
  headed (2*height m r) (fun k => productCell m r (k / width r) (k % width r))

def decode (r a : ℕ) : Selection r := fun j => a.testBit (width r*j.val)

theorem encoded_digit {r : ℕ} (m : ℕ) (x : Selection r) {j : ℕ} (hj : j < blocks m r) :
    digit (base r) (encoded m x) j = choice x j := by
  rw [← digit_payload x]
  apply digit_congr_low (h := height m r) (by simp [width]) (Nat.mul_le_mul_left _ (by omega))
  exact add_head_mod _ _

theorem encoded_fits (I : Instance) (x : Selection I.cols) :
    Fits (factorMask I.rows I.cols) (encoded I.rows x) := by
  have hs := (operands_small I x).1
  rw [factorMask, fits_headed_blocks (by simp [width])]
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [pow_succ]
    change headValue I.rows I.cols + payload x < headValue I.rows I.cols * 2
    omega
  · intro j hj t ht
    rw [encoded_digit _ _ hj]
    unfold selectorCell
    by_cases ht₀ : t=0
    · subst t
      by_cases hjr : j<I.cols
      · simp [hjr]
      · simp [hjr, choice]
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t by omega)
      have hbit := Nat.testBit_lt_two_pow
        (show choice x j < 2^t by have := choice_le x j; simp only [pow_one] at hpow; omega)
      simp [ht₀,hbit]

theorem decode_encode (m r : ℕ) (x : Selection r) : decode r (encoded m x) = x := by
  funext j
  unfold decode
  have h := testBit_block (b := width r) (n := encoded m x) (j := j.val) (t := 0)
    (by simp [width])
  rw [Nat.add_zero, encoded_digit _ _ (show j.val < blocks m r by
    have := j.isLt; unfold blocks; omega)] at h
  rw [←h]
  simp only [choice, j.isLt, dite_true]
  cases x j <;> decide

/-- Fixed cells and the decoded selector bits exhaust all positions of the input word. -/
theorem encode_decode (I : Instance) {a : ℕ} (ha : Fits (factorMask I.rows I.cols) a) :
    encoded I.rows (decode I.cols a) = a := by
  let r := I.cols
  let m := I.rows
  let x := decode r a
  have he := encoded_fits I x
  let h := height m r
  let f := fun k => selectorCell r (k / width r) (k % width r)
  change Fits (headed h f) a at ha
  change Fits (headed h f) (encoded m x) at he
  rw [headed, fits_tabulate] at he ha
  apply eq_of_low_bits he.1 ha.1
  intro k hk
  have he' := he.2 k hk
  have ha' := ha.2 k hk
  by_cases htop : k = h
  · simp [htop] at he' ha'; rw [htop]; exact he'.trans ha'.symm
  simp only [htop, ↓reduceIte] at he' ha'
  change agrees (selectorCell r (k / width r) (k % width r)) _ at he' ha'
  by_cases hfree : k/width r < r ∧ k%width r = 0
  · let u : Fin r := ⟨k/width r,hfree.1⟩
    have hpos : width r*(k/width r) = k := by
      have e := Nat.mod_add_div k (width r)
      omega
    have eqb := congrFun (decode_encode m r x) u
    change (encoded m x).testBit (width r*(k/width r)) = a.testBit (width r*(k/width r)) at eqb
    simpa only [hpos] using eqb
  · simp [selectorCell,hfree] at he' ha'
    exact he'.trans ha'.symm

theorem target_mod (r i : ℕ) : (target r i) % stride r = r := by
  have h : r < stride r := by simp [stride]
  simp [target, Nat.mod_eq_of_lt h]

theorem fits_product {m r z : ℕ} :
    Fits (productMask m r) z ↔ 2^(2*height m r) ≤ z ∧ z < 2^(2*height m r+1) ∧
      ∀ i < m, digit (base r) z (target r i) = 1 := by
  have hp : 0 < width r := by simp [width]
  have he : 2*height m r = width r*(2*blocks m r) := by unfold height; ring
  rw [productMask, he, fits_headed_blocks hp]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro hc i hi
    have hj := target_lt (r := r) hi
    have ht : target r i < 2*blocks m r := by unfold blocks; omega
    apply eq_of_low_bits (Nat.mod_lt _ (Nat.two_pow_pos _)) (base_one_lt r)
    intro t h
    change (digit (base r) z (target r i)).testBit t = (1:ℕ).testBit t
    simpa only [productCell,hj,target_mod,and_self,ite_true,agrees_some] using hc _ ht t h
  · intro hc j _ t _
    unfold productCell
    split
    next hj =>
      have hjm : j/stride r < m := Nat.div_lt_of_lt_mul (by simpa only [span,Nat.mul_comm] using hj.1)
      have htar : target r (j/stride r) = j := by
        have h := Nat.mod_add_div j (stride r)
        rw [hj.2] at h
        simpa [target,Nat.mul_comm,Nat.add_comm] using h
      have h := hc _ hjm
      rw [htar] at h
      simp [h]
    next => simp

theorem encoded_product_fits (I : Instance) (x : Selection I.cols) :
    Fits (productMask I.rows I.cols) (encoded I.rows x * known I) ↔ IsCover I x := by
  rw [fits_product]
  obtain ⟨ha,hd⟩ := operands_small I x
  have bounds := high_product_bounds ha hd
  constructor
  · intro h i hi
    rw [←encoded_counts_row I x hi]
    exact h.2.2 i hi
  · intro h
    exact ⟨bounds.1,bounds.2,fun i hi => (encoded_counts_row I x hi).trans (h i hi)⟩

end BinaryMultiplication
