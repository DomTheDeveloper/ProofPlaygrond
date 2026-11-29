module
public import Lean
public section
namespace PascalBit

/-- A complete binary tree of depth n stores an integer signal on n bits. -/
inductive Signal : Nat → Type where
  | leaf : Int → Signal 0
  | node {n : Nat} : Signal n → Signal n → Signal (n+1)

namespace Signal

def zip (op : Int → Int → Int) : {n : Nat} → Signal n → Signal n → Signal n
  | _, .leaf a, .leaf b => .leaf (op a b)
  | _, .node a b, .node c d => .node (zip op a c) (zip op b d)

def energy : {n : Nat} → Signal n → Int
  | _, .leaf a => a*a
  | _, .node a b => energy a + energy b

def transform : {n : Nat} → Signal n → Signal n
  | _, .leaf a => .leaf a
  | _, .node a b =>
    let left := transform a
    let right := transform b
    .node (zip (·+·) left right) (zip (·-·) left right)

def signed : {n : Nat} → Signal n → Prop
  | _, .leaf a => a=1 ∨ a=(-1)
  | _, .node a b => signed a ∧ signed b

theorem parallelogram {n : Nat} (a b : Signal n) :
    energy (zip (·+·) a b) + energy (zip (·-·) a b) = 2*(energy a + energy b) := by
  induction a with
  | leaf s =>
    cases b with
    | leaf t =>
      simp only [zip,energy]
      grind
  | node l r ihl ihr =>
    cases b with
    | node x y =>
      have h₁ := ihl x
      have h₂ := ihr y
      simp only [zip,energy]
      omega

theorem parseval {n : Nat} (a : Signal n) : energy (transform a) = (2:Int)^n * energy a := by
  induction a with
  | leaf v => simp [transform,energy]
  | node l r ihl ihr =>
    simp only [transform,energy,parallelogram,ihl,ihr,Int.pow_succ]
    grind

theorem signEnergy {n : Nat} (a : Signal n) (h : signed a) : energy a=(2:Int)^n := by
  induction a with
  | leaf v =>
    rcases h with h|h <;> simp [energy,h]
  | node l r ihl ihr =>
    have h₁ := ihl h.1
    have h₂ := ihr h.2
    simp only [energy,h₁,h₂,Int.pow_succ]
    omega

theorem signWalshEnergy {n : Nat} (a : Signal n) (h : signed a) :
    energy (transform a) = (2:Int)^n * (2:Int)^n := by rw [parseval,signEnergy a h]

end Signal
#print axioms Signal.parallelogram
#print axioms Signal.parseval
#print axioms Signal.signEnergy
#print axioms Signal.signWalshEnergy
end PascalBit
