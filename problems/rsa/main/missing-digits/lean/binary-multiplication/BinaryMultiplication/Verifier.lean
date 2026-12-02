module

public import BinaryMultiplication.Printer

@[expose] public section

namespace BinaryMultiplication
namespace Verifier
abbrev Word := List Bool

def num : Word → ℕ
  | [] => 0
  | b::w => b.toNat + 2*num w

theorem value_eq (w : Word) : value w = num w := by
  induction w with
  | nil => simp [value,pack,num]
  | cons b w ih =>
    unfold value at *
    simp only [List.length_cons,pack_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,num]
    rw [ih]

theorem num_split (w : Word) : num w = (w.headD false).toNat + 2*num w.tail := by cases w <;> rfl

def sumBit (a b c : Bool) := xor (xor a b) c
def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem fullAdder (a b c : Bool) :
    (sumBit a b c).toNat + 2*(carry a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- The counter gives the remaining number of binary columns. The final carry is retained. -/
def addWord : ℕ → Word → Word → Bool → Word
  | 0, _, _, c => [c]
  | k+1, a, b, c =>
    let x := a.headD false
    let y := b.headD false
    sumBit x y c :: addWord k a.tail b.tail (carry x y c)

theorem addWord_length (k : ℕ) (a b : Word) (c : Bool) : (addWord k a b c).length = k+1 := by
  induction k generalizing a b c with
  | zero => rfl
  | succ k ih => simp [addWord,ih]

theorem addWord_correct (k : ℕ) (a b : Word) (c : Bool) (ha : a.length ≤ k) (hb : b.length ≤ k) :
    num (addWord k a b c) = num a + num b + c.toNat := by
  induction k generalizing a b c with
  | zero => cases a <;> cases b <;> simp_all [num,addWord]
  | succ k ih =>
    have h₁ : a.tail.length ≤ k := by simp only [List.length_tail]; omega
    have h₂ : b.tail.length ≤ k := by simp only [List.length_tail]; omega
    simp only [addWord,num,ih _ _ _ h₁ h₂]
    have h := fullAdder (a.headD false) (b.headD false) c
    have h₃ := num_split a
    have h₄ := num_split b
    omega

/-- Cost counts one unit per fixed Boolean/list operation up to a constant factor.
    It charges scans for list lengths, the full adder's columns, and the row shifts. -/
def multiply (a : Word) : Word → Word × ℕ
  | [] => ([],1)
  | d::ds =>
    let (z,u) := multiply a ds
    let y := false::z
    if d then
      let k := max a.length y.length
      (addWord k a y false, u+a.length+y.length+k+4)
    else (y,u+2)

theorem multiply_spec (a w : Word) :
    num (multiply a w).1 = num a*num w ∧
    (multiply a w).1.length ≤ a.length+2*w.length ∧
    (multiply a w).2 ≤ (w.length+1)*(4*(a.length+2*w.length+4)) := by
  induction w with
  | nil => simp [multiply,num]; omega
  | cons d ds ih =>
    obtain ⟨hv,hl,hc⟩ := ih
    let z := (multiply a ds).1
    let u := (multiply a ds).2
    let k := max a.length (z.length+1)
    have hk : k ≤ a.length+2*ds.length+1 := by
      unfold k; apply max_le (by omega); change (multiply a ds).1.length+1 ≤ _; omega
    have h₁ := addWord_correct k a (false::z) false (le_max_left _ _) (le_max_right _ _)
    have h₂ := addWord_length k a (false::z) false
    have hcost : (ds.length + 1 + 1) * (4*(a.length+2*(ds.length+1)+4)) ≥
        (ds.length+1)*(4*(a.length+2*ds.length+4)) + 4*(a.length+2*ds.length+4) := by
      rw [Nat.succ_mul]; apply Nat.add_le_add
      · apply Nat.mul_le_mul_left; omega
      · omega
    cases d with
    | false =>
      change num (false::z) = num a * num (false::ds) ∧ z.length+1 ≤ _ ∧ u+2 ≤ _
      simp only [num,Bool.toNat_false,zero_add,List.length_cons]
      change num z = _ at hv
      change z.length ≤ _ at hl
      change u ≤ _ at hc
      exact ⟨by rw [hv]; ring, by omega, by omega⟩
    | true =>
      change num (addWord k a (false::z) false) = num a * num (true::ds) ∧
        (addWord k a (false::z) false).length ≤ _ ∧ u+a.length+(z.length+1)+k+4 ≤ _
      simp only [h₁,h₂,num,Bool.toNat_true,Bool.toNat_false,zero_add,Nat.add_zero,List.length_cons]
      change num z = _ at hv
      change z.length ≤ _ at hl
      change u ≤ _ at hc
      exact ⟨by rw [hv]; ring, by omega, by omega⟩

def allZero : Word → Bool
  | [] => true
  | b::w => !b && allZero w

theorem allZero_spec (w : Word) : allZero w = true ↔ num w = 0 := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [allZero,num,ih]

def agreesB : Option Bool → Bool → Bool
  | none, _ => true
  | some x, y => y == x

theorem agreesB_spec (c : Option Bool) (b : Bool) : agreesB c b = true ↔ agrees c b := by
  cases c <;> simp [agreesB]

def compareMask : Mask → Word → Bool
  | [], w => allZero w
  | c::cs, w => agreesB c (w.headD false) && compareMask cs w.tail

theorem fits_cons (c : Option Bool) (cs : Mask) (v : ℕ) :
    Fits (c::cs) v ↔ agrees c (v.testBit 0) ∧ Fits cs (v/2) := by
  have hbit (i : ℕ) : (v/2).testBit i = v.testBit (i+1) := by
    simpa only [pow_one] using (Nat.testBit_div_two_pow (n := 1) v i)
  unfold Fits
  simp only [List.length_cons,pow_succ]
  constructor
  · rintro ⟨hw,hc⟩
    refine ⟨hc 0 (by omega), (Nat.div_lt_iff_lt_mul (by decide)).mpr hw, ?_⟩
    intro i hi
    rw [hbit]
    exact hc (i+1) (by omega)
  · rintro ⟨h₀,hw,hc⟩
    refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mp hw,?_⟩
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      change agrees cs[i] (v.testBit (i+1))
      simpa only [hbit] using hc i (by omega)

theorem num_parts (w : Word) : (num w).testBit 0 = w.headD false ∧ num w / 2 = num w.tail := by
  have h := num_split w
  have hl := Bool.toNat_le (w.headD false)
  have hdiv : num w / 2 = num w.tail := by omega
  have hlow := bit_as_digit (num w) 0
  simp only [digit,pow_zero,Nat.div_one] at hlow
  have hm := Nat.mod_add_div (num w) 2
  have he : ((num w).testBit 0).toNat = (w.headD false).toNat := by omega
  exact ⟨by cases hb : (num w).testBit 0 <;> cases hc : w.headD false <;> simp_all, hdiv⟩

theorem compareMask_correct (M : Mask) (w : Word) : compareMask M w = true ↔ Fits M (num w) := by
  induction M generalizing w with
  | nil => simp [compareMask,allZero_spec,Fits]
  | cons c cs ih =>
    rw [compareMask,Bool.and_eq_true,agreesB_spec,ih,fits_cons,(num_parts w).1,(num_parts w).2]

def rowsCheck (a : Word) : List Bool → List Mask → Bool
  | [], [] => true
  | b::bs, M::Ms => compareMask M (if b then a else []) && rowsCheck a bs Ms
  | _, _ => false

theorem rowsCheck_correct (a : Word) (w : List Bool) (rows : List Mask) :
    rowsCheck a w rows = true ↔ List.Forall₂ (fun bit row => Fits row (partialValue (num a) bit)) w rows := by
  induction w generalizing rows with
  | nil => cases rows <;> simp [rowsCheck]
  | cons b bs ih =>
    cases rows with
    | nil => simp [rowsCheck]
    | cons row rows => cases b <;> simp [rowsCheck,compareMask_correct,ih,partialValue,num]

def compareCost (M : Mask) (w : Word) := M.length + w.length + 1

def rowsCost (a : Word) : List Bool → List Mask → ℕ
  | b::bs, M::Ms => compareCost M (if b then a else []) + rowsCost a bs Ms + 1
  | _, _ => 1

theorem rowsCost_bound (a : Word) (bs : List Bool) (ms : List Mask) :
    rowsCost a bs ms ≤ 1 + (ms.map List.length).sum + bs.length*(a.length+2) := by
  induction bs generalizing ms with
  | nil => cases ms <;> simp [rowsCost]
  | cons b bs ih =>
    cases ms with
    | nil => simp [rowsCost]
    | cons M ms =>
      have h := ih ms
      cases b <;> simp only [rowsCost,compareCost,Bool.false_eq_true,ite_false,ite_true,
        List.length_nil,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] <;> omega

/-- A certificate is precisely the proposed multiplicand word, padded to the printed width. -/
def check (P : Puzzle) (a : Word) : Bool × ℕ :=
  let (z,u) := multiply a P.multiplier
  (decide (a.length=P.factor.length) && compareMask P.factor a &&
    compareMask P.product z && rowsCheck a P.multiplier P.partials,
   u + compareCost P.factor a + compareCost P.product z + rowsCost a P.multiplier P.partials +
     a.length + P.factor.length + 4)

theorem check_correct (P : Puzzle) (a : Word) : (check P a).1 = true ↔
    a.length = P.factor.length ∧ Restores P (num a) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,compareMask_correct,rowsCheck_correct,
    (multiply_spec a P.multiplier).1,Restores,value_eq,and_assoc]

theorem check_cost (P : Puzzle) (a : Word) :
    (check P a).2 ≤ 32*(P.cells+a.length+2)^2 := by
  obtain ⟨_,hl,hc⟩ := multiply_spec a P.multiplier
  have hr := rowsCost_bound a P.multiplier P.partials
  let S := P.cells+a.length+2
  have hs : P.factor.length + P.multiplier.length + P.product.length +
      (P.partials.map List.length).sum + a.length + 2 = S := rfl
  have hm : (P.multiplier.length+1)*(4*(a.length+2*P.multiplier.length+4)) ≤ S*(8*S) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm' : P.multiplier.length*(a.length+2) ≤ S*S := Nat.mul_le_mul (by omega) (by omega)
  change _ ≤ 32*S^2
  simp only [check,compareCost]
  nlinarith only [hl,hc,hr,hm,hm',hs,Nat.le_mul_self S]

theorem accepts_iff (P : Puzzle) : (∃ a, Restores P a) ↔
    ∃ w : Word, w.length = P.factor.length ∧ (check P w).1 = true := by
  constructor
  · rintro ⟨a,ha⟩
    let w := List.ofFn (fun i : Fin P.factor.length => a.testBit i.val)
    have hw : w.length = P.factor.length := by simp [w]
    have hv : num w = a := (value_eq w).symm.trans (value_bits ha.1.1)
    exact ⟨w,hw,(check_correct P w).mpr ⟨hw,hv ▸ ha⟩⟩
  · rintro ⟨w,_,hw⟩; exact ⟨_,((check_correct P w).mp hw).2⟩

end Verifier
end BinaryMultiplication
