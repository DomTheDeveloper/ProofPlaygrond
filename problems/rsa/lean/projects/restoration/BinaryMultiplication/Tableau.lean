module

public import BinaryMultiplication.Restoration

@[expose] public section

namespace BinaryMultiplication
open Finset

/-- Ordinary little-endian binary words, with no blanks in the multiplier. -/
def value (w : List Bool) : ℕ :=
  pack 2 w.length (fun j => (w[j]?.getD false).toNat)

theorem bit_as_digit (v j : ℕ) : (v.testBit j).toNat = digit 2 v j := by
  have h := testBit_block (b := 1) (n := v) (j := j) (t := 0) (by decide)
  simp only [pow_one,one_mul,Nat.add_zero] at h
  have hd : digit 2 v j < 2 := Nat.mod_lt _ (by decide)
  rw [←h]
  rcases (by omega : digit 2 v j = 0 ∨ digit 2 v j = 1) with he|he <;> rw [he] <;> decide

theorem value_bits {n v : ℕ} (hv : v < 2^n) :
    value (List.ofFn (fun i : Fin n => v.testBit i.val)) = v := by
  unfold value
  simp only [List.length_ofFn]
  trans pack 2 n (digit 2 v)
  · unfold pack
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    simp [h, bit_as_digit]
  · exact pack_digits (by decide) hv

/-- The emitted multiplier bit requires at most one incidence-table lookup. -/
def printedBit (I : Instance) (k : ℕ) : Bool :=
  if k=height I.rows I.cols then true
  else if k % width I.cols = 0 ∧ k / width I.cols < span I.rows I.cols then
    decide (multiplierDigit I (k / width I.cols) = 1)
  else false

theorem constant_digit (I : Instance) (j : ℕ) :
    digit (base I.cols) (constantPayload I) j =
    if j < span I.rows I.cols then multiplierDigit I j else 0 := by
  by_cases hj : j < span I.rows I.cols
  · simp only [hj,ite_true]
    exact digit_pack (by positivity) _
      (fun i _ => lt_of_le_of_lt (multiplierDigit_le I i) (base_one_lt _)) hj
  · simp only [hj,ite_false]
    exact digit_past (by positivity) (constant_lt I) (by omega)

theorem printed_correct (I : Instance) {k : ℕ} (hk : k < height I.rows I.cols + 1) :
    printedBit I k = (known I).testBit k := by
  let b := width I.cols
  have hp : 0 < b := by simp [b,width]
  have hs := (operands_small I (fun _ => false)).2
  have hd : constantPayload I < 2^height I.rows I.cols := by change _ < headValue _ _; omega
  unfold printedBit known headValue
  by_cases hh : k = height I.rows I.cols
  · subst k
    simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
  simp only [hh,ite_false]
  rw [Nat.testBit_two_pow_add_gt (by omega)]
  have hpos : b*(k/b)+k%b = k := by simpa only [Nat.add_comm] using Nat.mod_add_div k b
  have ht := Nat.mod_lt k hp
  have h := testBit_block (n := constantPayload I) (j := k/b) ht
  rw [hpos] at h
  change (digit (base I.cols) (constantPayload I) (k/b)).testBit (k%b) = _ at h
  rw [←h, constant_digit]
  change (if k%b=0 ∧ k/b < span I.rows I.cols then _ else false) = _
  by_cases hz : k%b=0 <;> by_cases hj : k/b < span I.rows I.cols
  · have hl := multiplierDigit_le I (k/b)
    rcases (by omega : multiplierDigit I (k/b)=0 ∨ multiplierDigit I (k/b)=1) with he|he <;>
      simp [hz,hj,he,b]
  · simp [hz,hj]
  · have hl := multiplierDigit_le I (k/b)
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k%b by omega)
    have he := Nat.testBit_lt_two_pow (show multiplierDigit I (k/b) < 2^(k%b) by
      simp only [pow_one] at hpow; omega)
    simp [hz,hj,he]
  · simp [hz,hj]

def printedWord (I : Instance) : List Bool :=
  List.ofFn (fun i : Fin (height I.rows I.cols+1) => printedBit I i)

theorem printed_value (I : Instance) : value (printedWord I) = known I := by
  have he : (fun i : Fin (height I.rows I.cols+1) => printedBit I i) =
      (fun i : Fin (height I.rows I.cols+1) => (known I).testBit i.val) :=
    funext (fun i => printed_correct I i.isLt)
  unfold printedWord
  rw [he]
  apply value_bits
  have hd := (operands_small I (fun _ => false)).2
  rw [pow_succ]
  change headValue I.rows I.cols + constantPayload I < headValue I.rows I.cols * 2
  omega

/-- A puzzle contains the three printed words and an explicit mask for each partial row.
    Row i is shifted i places for the final sum. -/
structure Puzzle where
  factor : Mask
  multiplier : List Bool
  product : Mask
  partials : List Mask

def partialValue (a : ℕ) (bit : Bool) : ℕ := if bit then a else 0

def Restores (P : Puzzle) (a : ℕ) : Prop :=
  Fits P.factor a ∧ Fits P.product (a * value P.multiplier) ∧
  List.Forall₂ (fun bit row => Fits row (partialValue a bit)) P.multiplier P.partials

/-- The column shifts of the partial rows add to precisely the specified product. -/
theorem partials_add (a : ℕ) (w : List Bool) :
    pack 2 w.length (fun j => partialValue a (w[j]?.getD false)) = a*value w := by
  unfold value pack
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  cases hb : (w[j]?.getD false) <;> simp [partialValue,hb]

def rowMask (h : ℕ) (bit : Bool) : Mask :=
  if bit then headed h (fun _ => none) else [some false]

theorem canonical_rows (h a : ℕ) (w : List Bool) (hl : 2^h ≤ a) (hu : a < 2^(h+1)) :
    List.Forall₂ (fun bit row => Fits row (partialValue a bit)) w (w.map (rowMask h)) := by
  induction w with
  | nil => exact .nil
  | cons bit w ih =>
    apply List.Forall₂.cons _ ih
    cases bit with
    | false =>
      change Fits [some false] 0
      simp [Fits,agrees]
    | true =>
      change Fits (headed h (fun _ => none)) a
      exact fits_headed.mpr ⟨hl,hu,fun _ _ => agrees_none _⟩

def reduce (I : Instance) : Puzzle :=
  let w := printedWord I
  ⟨factorMask I.rows I.cols, w, productMask I.rows I.cols, w.map (rowMask (height I.rows I.cols))⟩

theorem restores_iff (I : Instance) (a : ℕ) :
    Restores (reduce I) a ↔ Fits (factorMask I.rows I.cols) a ∧
      Fits (productMask I.rows I.cols) (a*known I) := by
  unfold Restores reduce
  simp only [printed_value]
  constructor
  · intro h; exact ⟨h.1,h.2.1⟩
  · rintro ⟨ha,hz⟩
    have hw := fits_headed.mp ha
    exact ⟨ha,hz,canonical_rows _ _ _ hw.1 hw.2.1⟩

theorem restores_encoded_iff (I : Instance) (x : Selection I.cols) :
    Restores (reduce I) (encoded I.rows x) ↔ IsCover I x := by
  rw [restores_iff, encoded_product_fits]
  exact and_iff_right (encoded_fits I x)

def CoverWitness (I : Instance) := {x : Selection I.cols // IsCover I x}
def RestorationWitness (P : Puzzle) := {a : ℕ // Restores P a}

/-- All covers correspond bijectively to all restorations of the printed tableau. -/
def coverEquivRestoration (I : Instance) : CoverWitness I ≃ RestorationWitness (reduce I) where
  toFun x := ⟨encoded I.rows x.val, (restores_encoded_iff I x.val).mpr x.property⟩
  invFun a := ⟨decode I.cols a.val, by
    apply (restores_encoded_iff I _).mp
    rw [encode_decode I ((restores_iff I _).mp a.property).1]
    exact a.property⟩
  left_inv x := Subtype.ext (decode_encode _ _ _)
  right_inv a := Subtype.ext (encode_decode I ((restores_iff I _).mp a.property).1)

theorem exactCover_iff_restorable (I : Instance) :
    (∃ x, IsCover I x) ↔ ∃ a, Restores (reduce I) a := by
  constructor
  · rintro ⟨x,hx⟩; exact ⟨_, ((coverEquivRestoration I) ⟨x,hx⟩).property⟩
  · rintro ⟨a,ha⟩; exact ⟨_, ((coverEquivRestoration I).symm ⟨a,ha⟩).property⟩

end BinaryMultiplication
