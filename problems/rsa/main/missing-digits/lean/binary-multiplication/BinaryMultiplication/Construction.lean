module

public import BinaryMultiplication.Masks

@[expose] public section

namespace BinaryMultiplication
open Finset

/-- The source is a finite, dense, row-major Boolean table. -/
structure Instance where
  rows : ℕ
  cols : ℕ
  cells : List Bool
  complete : cells.length = rows * cols

def Instance.entry (I : Instance) (i j : ℕ) : Bool :=
  (I.cells[i*I.cols+j]?).getD false

abbrev Selection (r : ℕ) := Fin r → Bool

def choice {r : ℕ} (x : Selection r) (j : ℕ) : ℕ :=
  if h : j < r then (x ⟨j,h⟩).toNat else 0

theorem choice_le {r : ℕ} (x : Selection r) (j : ℕ) : choice x j ≤ 1 := by
  unfold choice
  split <;> simp [Bool.toNat_le]

def rowCount (I : Instance) (x : Selection I.cols) (i : ℕ) : ℕ :=
  ∑ j ∈ range I.cols, choice x j * (I.entry i j).toNat

def IsCover (I : Instance) (x : Selection I.cols) : Prop :=
  ∀ i < I.rows, rowCount I x i = 1

abbrev stride (r : ℕ) := r+1
abbrev span (m r : ℕ) := m * stride r
abbrev target (r i : ℕ) := i * stride r + r
abbrev width (r : ℕ) := r+2
abbrev base (r : ℕ) := 2 ^ width r
abbrev blocks (m r : ℕ) := r + span m r + 3
abbrev height (m r : ℕ) := width r * blocks m r
abbrev headValue (m r : ℕ) := 2 ^ height m r

theorem base_large (r : ℕ) : r < base r := lt_trans (by omega : r < r+2) Nat.lt_two_pow_self
theorem base_one_lt (r : ℕ) : 1 < base r :=
  lt_trans (by omega : 1 < r+2) Nat.lt_two_pow_self

def multiplierDigit (I : Instance) (v : ℕ) : ℕ :=
  if 0 < v % stride I.cols then
    (I.entry (v / stride I.cols) (I.cols - v % stride I.cols)).toNat
  else 0

theorem multiplierDigit_le (I : Instance) (v : ℕ) : multiplierDigit I v ≤ 1 := by
  unfold multiplierDigit
  split <;> simp [Bool.toNat_le]

def payload {r : ℕ} (x : Selection r) : ℕ := pack (base r) r (choice x)
def constantPayload (I : Instance) : ℕ :=
  pack (base I.cols) (span I.rows I.cols) (multiplierDigit I)

theorem target_lt {m r i : ℕ} (hi : i<m) : target r i < span m r := by
  have h := Nat.mul_le_mul_right (r+1) (show i+1 ≤ m by omega)
  rw [Nat.succ_mul] at h
  unfold target span stride
  omega

theorem matrix_at_offset (I : Instance) {i j : ℕ} (hj : j < I.cols) :
    multiplierDigit I (target I.cols i - j) = (I.entry i j).toNat := by
  let r := I.cols
  have hp : 0 < stride r := by simp [stride]
  have hr : r-j < stride r := by dsimp [stride]; omega
  have hd : 0 < r-j := by change 0 < I.cols-j; omega
  have hk : target r i - j = i*stride r + (r-j) := by
    unfold target; have : j ≤ r := by exact Nat.le_of_lt hj
    omega
  change multiplierDigit I (target r i - j) = _
  rw [hk]
  have hdiv : (i*stride r+(r-j))/stride r = i := by
    rw [Nat.mul_comm i _, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (i*stride r+(r-j))%stride r = r-j := by simp [Nat.mod_eq_of_lt hr]
  change (if 0 < (i*stride r+(r-j))%stride r then
    (I.entry ((i*stride r+(r-j))/stride r) (r-(i*stride r+(r-j))%stride r)).toNat else 0) = _
  rw [hmod,hdiv,ite_eq_left hd, show r-(r-j)=j by omega]

/-- The product's designated base digit is the number of sets covering a row. -/
theorem product_counts_row (I : Instance) (x : Selection I.cols) {i : ℕ} (hi : i < I.rows) :
    digit (base I.cols) (payload x * constantPayload I) (target I.cols i) = rowCount I x i := by
  have hk := target_lt (r := I.cols) hi
  unfold payload constantPayload
  rw [product_digit (base_large _) _ _ (fun j _ => choice_le x j)
    (fun j _ => multiplierDigit_le I j) (by omega)]
  unfold column rowCount
  apply sum_congr rfl
  intro j hj
  have hj := mem_range.mp hj
  have hjk : j ≤ target I.cols i := by unfold target; omega
  rw [one_diagonal, ite_eq_left (show j ≤ target I.cols i ∧ target I.cols i-j < span I.rows I.cols by omega),
    matrix_at_offset I hj]

theorem digit_past {B u r j : ℕ} (hB : 0 < B) (hu : u < B^r) (hj : r ≤ j) :
    digit B u j = 0 := by
  have h := Nat.pow_le_pow_right hB hj
  simp [digit,Nat.div_eq_of_lt (lt_of_lt_of_le hu h)]

theorem payload_lt {r : ℕ} (x : Selection r) : payload x < (base r)^r :=
  pack_lt (by positivity) _ (fun j _ => lt_of_le_of_lt (choice_le x j) (base_one_lt r))

theorem constant_lt (I : Instance) :
    constantPayload I < (base I.cols)^(span I.rows I.cols) :=
  pack_lt (by positivity) _ (fun j _ => lt_of_le_of_lt (multiplierDigit_le I j) (base_one_lt _))

theorem digit_payload {r : ℕ} (x : Selection r) (j : ℕ) :
    digit (base r) (payload x) j = choice x j := by
  by_cases hj : j < r
  · exact digit_pack (by positivity) _ (fun i _ => lt_of_le_of_lt (choice_le x i) (base_one_lt r)) hj
  · rw [digit_past (by positivity) (payload_lt x) (by omega)]
    simp [choice,hj]

theorem four_le_head {m r s : ℕ} (hs : s+1 ≤ blocks m r) :
    4 * (base r)^s ≤ headValue m r := by
  have h := Nat.mul_le_mul_left (width r) hs
  rw [Nat.mul_succ] at h
  have hh : width r*s+2 ≤ height m r := by
    change width r*s+2 ≤ width r * blocks m r
    have : 2 ≤ width r := by simp [width]
    omega
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) hh
  calc
    4 * (base r)^s = (2 ^ (width r * s)) * 4 := by rw [pow_mul, Nat.mul_comm]
    _ = 2^(width r*s+2) := by rw [pow_add]; rfl
    _ ≤ _ := hp

theorem operands_small (I : Instance) (x : Selection I.cols) :
    4 * payload x < headValue I.rows I.cols ∧ 4 * constantPayload I < headValue I.rows I.cols := by
  constructor
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (payload_lt x) (by decide))
      (four_le_head (by unfold blocks; omega))
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (constant_lt I) (by decide))
      (four_le_head (by unfold blocks; omega))

def encoded {r : ℕ} (m : ℕ) (x : Selection r) := headValue m r + payload x
def known (I : Instance) := headValue I.rows I.cols + constantPayload I

theorem high_product_bounds {h a d : ℕ} (ha : 4*a < 2^h) (hd : 4*d < 2^h) :
    2^(2*h) ≤ (2^h+a)*(2^h+d) ∧ (2^h+a)*(2^h+d) < 2^(2*h+1) := by
  rw [two_mul, pow_succ, pow_add]
  constructor
  · exact Nat.mul_le_mul (by omega) (by omega)
  · have h₁ := Nat.mul_lt_mul_of_pos_right (show 4*(2^h+a) < 5*2^h by omega)
        (show 0 < 4*(2^h+d) by positivity)
    have h₂ := Nat.mul_lt_mul_of_pos_left (show 4*(2^h+d) < 5*2^h by omega)
        (show 0 < 5*2^h by positivity)
    nlinarith only [lt_trans h₁ h₂, Nat.zero_le (2^h*2^h)]

theorem add_head_mod (h a : ℕ) : (2^h+a)%2^h = a%2^h := by simp

theorem headed_product_mod (h a d : ℕ) :
    ((2^h+a)*(2^h+d))%2^h = (a*d)%2^h := by
  rw [Nat.mul_mod, add_head_mod, add_head_mod, ← Nat.mul_mod]

/-- The count remains visible after the two canonical leading digits are inserted. -/
theorem encoded_counts_row (I : Instance) (x : Selection I.cols) {i : ℕ} (hi : i<I.rows) :
    digit (base I.cols) (encoded I.rows x * known I) (target I.cols i) = rowCount I x i := by
  rw [← product_counts_row I x hi]
  apply digit_congr_low (h := height I.rows I.cols) (by simp [width])
  · apply Nat.mul_le_mul_left
    have hk := target_lt (r := I.cols) hi
    unfold blocks; omega
  · exact headed_product_mod _ _ _

end BinaryMultiplication
