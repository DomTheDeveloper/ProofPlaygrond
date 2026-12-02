module

public import BinaryMultiplication.Tableau

@[expose] public section

namespace BinaryMultiplication

/-- The explicit encoding includes one header mark for each row and each column. -/
def inputSize (I : Instance) := I.rows + I.cols + I.cells.length + 1

def Puzzle.cells (P : Puzzle) :=
  P.factor.length + P.multiplier.length + P.product.length + (P.partials.map List.length).sum

theorem rowMask_length_le (h : ℕ) (b : Bool) : (rowMask h b).length ≤ h+1 := by
  cases b <;> simp [rowMask,headed]

theorem row_cells_le (h : ℕ) (bs : List Bool) :
    ((bs.map (rowMask h)).map List.length).sum ≤ bs.length*(h+1) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := rowMask_length_le h b
    omega

theorem height_le (I : Instance) : height I.rows I.cols ≤ (inputSize I+3)^2 := by
  have h := I.complete
  have e : blocks I.rows I.cols = I.cols + I.cells.length + I.rows + 3 := by
    unfold blocks span stride; rw [h,Nat.mul_succ]; omega
  unfold height
  rw [e, pow_two]
  apply Nat.mul_le_mul <;> simp only [width,inputSize] <;> omega

theorem tableau_size (I : Instance) : (reduce I).cells ≤ ((inputSize I+3)^2+4)^2 := by
  let h := height I.rows I.cols
  let S := (inputSize I+3)^2
  have hl : h ≤ S := height_le I
  have hr := row_cells_le h (printedWord I)
  have hw : (printedWord I).length = h+1 := by simp only [printedWord,h,List.length_ofFn]
  rw [hw] at hr
  change (factorMask _ _).length + (printedWord I).length + (productMask _ _).length +
    (((printedWord I).map (rowMask h)).map List.length).sum ≤ (S+4)^2
  simp only [factorMask,productMask,headed,tabulate_length,hw]
  change (h+1)+(h+1)+(2*h+1)+_ ≤ _
  calc
    _ ≤ (h+1)+(h+1)+(2*h+1)+(h+1)*(h+1) := Nat.add_le_add_left hr _
    _ ≤ (h+4)^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

/-- A natural-coefficient polynomial written as an expression, without subtraction. -/
inductive Bound where
  | input
  | const (n : ℕ)
  | add (a b : Bound)
  | mul (a b : Bound)

def Bound.atSize : Bound → ℕ → ℕ
  | .input, n => n
  | .const c, _ => c
  | .add a b, n => a.atSize n + b.atSize n
  | .mul a b, n => a.atSize n * b.atSize n

theorem Bound.mono (a : Bound) {n m : ℕ} (h : n ≤ m) : a.atSize n ≤ a.atSize m := by
  induction a with
  | input => exact h
  | const => exact le_rfl
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb

/-- A fixed instruction on nonnegative unary counters. Booleans have codes 0 and 1. -/
inductive Op where | plus | minus | times | quot | rem | eq | lt | both

def Op.apply : Op → ℕ → ℕ → ℕ
  | .plus, x, y => x+y
  | .minus, x, y => x-y
  | .times, x, y => x*y
  | .quot, x, y => x/y
  | .rem, x, y => x%y
  | .eq, x, y => (decide (x=y)).toNat
  | .lt, x, y => (decide (x<y)).toNat
  | .both, x, y => (decide (x≠0 ∧ y≠0)).toNat

/-- Index operations have a deliberately conservative unary-work charge. For example,
    long division can use at most x successful subtractions of a positive divisor. -/
def opBudget (x y : ℕ) := (x+y+2)^2

theorem Op.result_le (op : Op) (x y : ℕ) : op.apply x y ≤ opBudget x y := by
  have hs : x+y+2 ≤ opBudget x y := by
    unfold opBudget; rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : x ≤ opBudget x y := by omega
  have h₂ : 1 ≤ opBudget x y := by omega
  cases op with
  | plus => unfold Op.apply opBudget; nlinarith
  | minus => exact (Nat.sub_le x y).trans h₁
  | times => unfold Op.apply opBudget; nlinarith
  | quot => exact (Nat.div_le_self x y).trans h₁
  | rem => exact (Nat.mod_le x y).trans h₁
  | eq | lt | both => exact (Bool.toNat_le _).trans h₂

/-- This language is only for printed indices. It cannot inspect a putative cover.
    An input read scans the explicit incidence word. -/
inductive Index where
  | rows | cols | pos | literal (c : ℕ)
  | op (f : Op) (a b : Index)
  | cond (p a b : Index)
  | readCell (index : Index)

/-- Evaluator and charged work. A read charges the whole input scan and its index.
    The two components are computed in the same structural recursion. -/
def Index.run (I : Instance) (k : ℕ) : Index → ℕ × ℕ
  | .rows => (I.rows,I.rows+1)
  | .cols => (I.cols,I.cols+1)
  | .pos => (k,k+1)
  | .literal c => (c,c+1)
  | .op f a b =>
    let (x,u) := a.run I k
    let (y,v) := b.run I k
    (f.apply x y, u+v+opBudget x y+1)
  | .cond p a b =>
    let (x,u) := p.run I k
    let (y,v) := if x≠0 then a.run I k else b.run I k
    (y,u+v+x+1)
  | .readCell z =>
    let (j,u) := z.run I k
    (((I.cells[j]?).getD false).toNat,u+I.cells.length+j+2)

def Index.eval (I : Instance) (k : ℕ) : Index → ℕ
  | .rows => I.rows
  | .cols => I.cols
  | .pos => k
  | .literal c => c
  | .op f a b => f.apply (a.eval I k) (b.eval I k)
  | .cond p a b => if p.eval I k ≠ 0 then a.eval I k else b.eval I k
  | .readCell z => ((I.cells[z.eval I k]?).getD false).toNat

theorem Index.run_value (e : Index) (I : Instance) (k : ℕ) : (e.run I k).1 = e.eval I k := by
  induction e with
  | rows | cols | pos | literal => rfl
  | op f a b ha hb => simp only [run,eval,ha,hb]
  | cond p a b hp ha hb =>
    by_cases h : p.eval I k ≠ 0 <;> simp [run,eval,hp,h,ha,hb]
  | readCell z hz => simp only [run,eval,hz]

def Index.bound : Index → Bound
  | .rows | .cols | .pos => .add .input (.const 1)
  | .literal c => .const (c+1)
  | .op _ a b =>
    let s := Bound.add (.add a.bound b.bound) (.const 2)
    .add s (.mul s s)
  | .cond p a b => .add (.add (.mul (.const 2) p.bound) (.add a.bound b.bound)) (.const 1)
  | .readCell j => .add (.add (.mul (.const 2) j.bound) .input) (.const 2)

theorem Index.run_bounded (e : Index) (I : Instance) (k n : ℕ)
    (hi : inputSize I ≤ n) (hk : k ≤ n) :
    (e.run I k).1 ≤ e.bound.atSize n ∧ (e.run I k).2 ≤ e.bound.atSize n := by
  have hm : I.rows ≤ n := by unfold inputSize at hi; omega
  have hr : I.cols ≤ n := by unfold inputSize at hi; omega
  have hl : I.cells.length ≤ n := by unfold inputSize at hi; omega
  induction e with
  | rows | cols | pos | literal =>
    simp only [Index.run,Index.bound,Bound.atSize]; omega
  | op f a b ha hb =>
    simp only [Index.run,Index.bound,Bound.atSize]
    have hargs : (a.run I k).1 + (b.run I k).1 + 2 ≤ a.bound.atSize n + b.bound.atSize n + 2 := by omega
    have hsq := Nat.mul_le_mul hargs hargs
    have hv := f.result_le (a.run I k).1 (b.run I k).1
    unfold opBudget at *; rw [pow_two] at *; omega
  | cond p a b hp ha hb =>
    simp only [Index.run,Index.bound,Bound.atSize]
    split <;> omega
  | readCell j hj =>
    simp only [Index.run,Index.bound,Bound.atSize]
    have := Bool.toNat_le ((I.cells[(j.run I k).1]?).getD false)
    omega

/- Each of the following finite programs emits the serialised cell code
   0 (fixed zero), 1 (fixed one), or 2 (blank). -/
namespace Program

def s := Index.op .plus .cols (.literal 1)
def b := Index.op .plus .cols (.literal 2)
def L := Index.op .times .rows s
def n := Index.op .plus (.op .plus .cols L) (.literal 3)
def H := Index.op .times b n
def j := Index.op .quot .pos b
def t := Index.op .rem .pos b
def slot := Index.op .rem j s
def address := Index.op .plus (.op .times (.op .quot j s) .cols) (.op .minus .cols slot)

def factor := Index.cond (.op .eq .pos H) (.literal 1)
  (.cond (.op .both (.op .lt j .cols) (.op .eq t (.literal 0))) (.literal 2) (.literal 0))

def multiplier := Index.cond (.op .eq .pos H) (.literal 1)
  (.cond (.op .both (.op .eq t (.literal 0)) (.op .lt j L))
    (.cond (.op .lt (.literal 0) slot) (.readCell address) (.literal 0)) (.literal 0))

def product := Index.cond (.op .eq .pos (.op .times (.literal 2) H)) (.literal 1)
  (.cond (.op .both (.op .lt j L) (.op .eq slot .cols))
    (.op .eq t (.literal 0)) (.literal 2))

def tag : Option Bool → ℕ | none => 2 | some f => f.toNat

private theorem bit_one (t : ℕ) : ((1:ℕ).testBit t) = decide (t=0) := by
  cases t with
  | zero => decide
  | succ t =>
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t+1 by omega)
    exact Nat.testBit_lt_two_pow (by simp only [pow_one] at h; omega)

theorem emits_factor (I : Instance) (k : ℕ) : (factor.run I k).1 =
    tag (if k=height I.rows I.cols then some true else selectorCell I.cols (k/width I.cols) (k%width I.cols)) := by
  rw [Index.run_value]
  simp only [factor,H,n,b,L,s,j,t,Index.eval,Op.apply,height,blocks,width,span,stride,selectorCell]
  by_cases h : k = (I.cols + 2) * (I.cols + I.rows * (I.cols+1) + 3) <;>
    by_cases hf : k / (I.cols+2) < I.cols <;> by_cases ht : k % (I.cols+2) = 0 <;> simp [h,hf,ht,tag]

theorem emits_multiplier (I : Instance) (k : ℕ) : (multiplier.run I k).1 = (printedBit I k).toNat := by
  rw [Index.run_value]
  simp only [multiplier,H,n,b,L,s,j,t,slot,address,Index.eval,Op.apply,height,blocks,width,span,stride,
    printedBit,multiplierDigit,Instance.entry]
  by_cases h : k = (I.cols + 2) * (I.cols + I.rows * (I.cols+1) + 3) <;>
    by_cases hu : k % (I.cols+2) = 0 <;> by_cases hv : k / (I.cols+2) < I.rows*(I.cols+1) <;>
    by_cases hs : 0 < k / (I.cols+2) % (I.cols+1) <;> simp [h,hu,hv,hs]

theorem emits_product (I : Instance) (k : ℕ) : (product.run I k).1 =
    tag (if k=2*height I.rows I.cols then some true else
      productCell I.rows I.cols (k/width I.cols) (k%width I.cols)) := by
  rw [Index.run_value]
  simp only [product,H,n,b,L,s,j,t,slot,Index.eval,Op.apply,height,blocks,width,span,stride,
    productCell,bit_one]
  by_cases h : k = 2*((I.cols + 2) * (I.cols + I.rows * (I.cols+1) + 3)) <;>
    by_cases hf : k/(I.cols+2) < I.rows*(I.cols+1) <;>
    by_cases ht : k/(I.cols+2) % (I.cols+1) = I.cols <;> simp [h,hf,ht,tag]
  rfl

end Program
end BinaryMultiplication
