module

public import BinaryMultiplication.Printer

@[expose] public section

namespace BinaryMultiplication
open Finset

def Bound.subst : Bound → Bound → Bound
  | .input, x => x
  | .const c, _ => .const c
  | .add a b, x => .add (a.subst x) (b.subst x)
  | .mul a b, x => .mul (a.subst x) (b.subst x)

theorem Bound.at_subst (x f : Bound) (n : ℕ) :
    (f.subst x).atSize n = f.atSize (x.atSize n) := by
  induction f with
  | input | const => rfl
  | add _ _ ha hb | mul _ _ ha hb => simp only [subst,atSize,ha,hb]

def dimBound : Bound :=
  let a := Bound.add .input (.const 3)
  .add (.add .input (.mul (.const 2) (.mul a a))) (.const 3)

def printScale : Bound :=
  .add (.add (.add (.add Program.H.bound Program.factor.bound) Program.multiplier.bound)
    Program.product.bound) (.add .input (.const 10))

def printPolynomial : Bound :=
  let R := printScale.subst dimBound
  .mul (.const 32) (.mul R R)

def untag (v : ℕ) : Option Bool := if v=0 then some false else if v=1 then some true else none

theorem untag_tag (c : Option Bool) : untag (Program.tag c) = c := by
  cases c with
  | none => rfl
  | some b => cases b <;> rfl

/-- Enumerate the actual programs at each printable bit. -/
def sequence (I : Instance) (e : Index) (n : ℕ) : List ℕ :=
  List.ofFn (fun k : Fin n => (e.run I k).1)

def plainRow (h : ℕ) (v : Bool) : Mask :=
  if v then List.replicate h none ++ [some true] else [some false]

theorem plainRow_eq (h : ℕ) (v : Bool) : plainRow h v = rowMask h v := by
  cases v with
  | false => rfl
  | true =>
    change List.replicate h none ++ [some true] = headed h (fun _ => none)
    apply List.ext_getElem
    · simp only [headed,tabulate_length,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    · intro i hi _
      have hk : i ≤ h := by simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hi; omega
      simp only [headed,tabulate,List.getElem_ofFn]
      by_cases he : i=h
      · subst i; simp
      · have hlt : i < h := by omega
        simp [List.getElem_append_left,hlt,he]

def printPuzzle (I : Instance) : Puzzle :=
  let h := (Program.H.run I 0).1
  let f := (sequence I Program.factor (h+1)).map untag
  let w := (sequence I Program.multiplier (h+1)).map (fun x => decide (x=1))
  let z := (sequence I Program.product (2*h+1)).map untag
  ⟨f,w,z,w.map (plainRow h)⟩

theorem height_program (I : Instance) : (Program.H.run I 0).1 = height I.rows I.cols := rfl

theorem printPuzzle_correct (I : Instance) : printPuzzle I = reduce I := by
  unfold printPuzzle reduce
  simp only [height_program,sequence,List.map_ofFn,Function.comp_def,Program.emits_factor,
    Program.emits_product,Program.emits_multiplier,untag_tag]
  have h (v : Bool) : decide (v.toNat=1) = v := by cases v <;> decide
  simp only [h,plainRow_eq,printedWord,List.map_ofFn,Function.comp_def]
  rfl

/-- One charge per evaluated instruction, cell conversion, append, and index advance.
    A unary index advance is charged k+4, including the list-cell overhead. -/
def sequenceWork (I : Instance) (e : Index) (n : ℕ) : ℕ :=
  ∑ k ∈ range n, ((e.run I k).2+(e.run I k).1+k+4)

theorem sequenceWork_le (I : Instance) (e : Index) {n N : ℕ}
    (hi : inputSize I ≤ N) (hn : n ≤ N) :
    sequenceWork I e n ≤ N*(2*e.bound.atSize N+N+4) := by
  unfold sequenceWork
  calc
    _ ≤ ∑ _k ∈ range n, (2*e.bound.atSize N+N+4) := by
      apply sum_le_sum
      intro k hk
      have hk := mem_range.mp hk
      have := e.run_bounded I k N hi (by omega)
      omega
    _ ≤ _ := by simp [Nat.mul_le_mul_right _ hn]

/-- Work of the uniform printer, including constructing the headers and all partial rows.
    Each partial row is one constant cell or a replicate followed by one append. -/
def printWork (I : Instance) :=
  let h := height I.rows I.cols
  (Program.H.run I 0).2 + sequenceWork I Program.factor (h+1) +
    sequenceWork I Program.multiplier (h+1) + sequenceWork I Program.product (2*h+1) +
    6*(h+2)^2 + inputSize I + 5

theorem printWork_polynomial (I : Instance) : printWork I ≤ printPolynomial.atSize (inputSize I) := by
  let n := inputSize I
  let h := height I.rows I.cols
  let N := dimBound.atSize n
  let R := printScale.atSize N
  have hN : N = n + 2*((n+3)*(n+3))+3 := rfl
  have hh : h ≤ (n+3)*(n+3) := by simpa only [pow_two] using height_le I
  have h₁ : h+1 ≤ N := by omega
  have h₂ : 2*h+1 ≤ N := by omega
  have hi : inputSize I ≤ N := by change n ≤ N; omega
  have hf := sequenceWork_le I Program.factor hi h₁
  have hw := sequenceWork_le I Program.multiplier hi h₁
  have hz := sequenceWork_le I Program.product hi h₂
  have hh' := (Program.H.run_bounded I 0 N hi (by omega)).2
  have hr : R = Program.H.bound.atSize N + Program.factor.bound.atSize N +
      Program.multiplier.bound.atSize N + Program.product.bound.atSize N + (N+10) := rfl
  have hN' : N ≤ R := by omega
  have hf' := Nat.mul_le_mul hN' (show 2*Program.factor.bound.atSize N+N+4 ≤ 3*R by omega)
  have hw' := Nat.mul_le_mul hN' (show 2*Program.multiplier.bound.atSize N+N+4 ≤ 3*R by omega)
  have hz' := Nat.mul_le_mul hN' (show 2*Program.product.bound.atSize N+N+4 ≤ 3*R by omega)
  have ha := Nat.mul_le_mul (show h+2 ≤ R by omega) (show h+2 ≤ R by omega)
  have hp : printPolynomial.atSize n = 32*(R*R) := by
    simp only [printPolynomial,Bound.atSize,Bound.at_subst,R,N]
  change printWork I ≤ printPolynomial.atSize n
  rw [hp]
  change (Program.H.run I 0).2 + sequenceWork I Program.factor (h+1) +
    sequenceWork I Program.multiplier (h+1) + sequenceWork I Program.product (2*h+1) +
    6*(h+2)^2 + n + 5 ≤ _
  have hhn : n+5 ≤ R := by omega
  have hrr : R ≤ R*R := Nat.le_mul_self R
  nlinarith only [hf,hw,hz,hh',hf',hw',hz',ha,hr,hhn,hrr,Nat.zero_le (Program.factor.bound.atSize N),
    Nat.zero_le (Program.multiplier.bound.atSize N),Nat.zero_le (Program.product.bound.atSize N),Nat.zero_le N]

end BinaryMultiplication
