import Lean.Elab.Tactic.Omega

/-! A public product-capped mediant tree, with an optional second pruning test. -/
namespace Antiprime.SparseTree

abbrev Ray := Nat × Nat

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

namespace Cell

def lo (s : Cell) : Ray := (s.a,s.b)
def hi (s : Cell) : Ray := (s.c,s.d)
def mid (s : Cell) : Ray := (s.a+s.c,s.b+s.d)
def left (s : Cell) : Cell := ⟨s.a,s.b,s.a+s.c,s.b+s.d⟩
def right (s : Cell) : Cell := ⟨s.a+s.c,s.b+s.d,s.c,s.d⟩
def size (s : Cell) : Nat := s.a+s.b+s.c+s.d
def product (s : Cell) : Nat := (s.a+s.c)*(s.b+s.d)
def Covers (s : Cell) (p q : Nat) : Prop := s.b*q ≤ s.a*p ∧ s.c*p ≤ s.d*q

structure Good (K : Nat) (s : Cell) : Prop where
  ha : 1 ≤ s.a
  hc : 1 ≤ s.c
  hb : s.a ≤ s.b
  hd : s.c ≤ s.d
  det : s.a*s.d = s.b*s.c+1
  loCap : s.a*s.b ≤ K
  hiCap : s.c*s.d ≤ K

private theorem children {s : Cell} {K : Nat} (h : Good K s) (hp : s.product < K) :
    Good K s.left ∧ Good K s.right := by
  rcases s with ⟨a,b,c,d⟩
  obtain ⟨ha,hc,hb,hd,det,loCap,hiCap⟩ := h
  simp only [left, right, product] at *
  have dl : a*(b+d) = b*(a+c)+1 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
    omega
  have dr : (a+c)*d = (b+d)*c+1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm d c]
    omega
  have sumPos : 1 ≤ a+c := by omega
  have sumOrder : a+c ≤ b+d := by omega
  have sumCap : (a+c)*(b+d) ≤ K := Nat.le_of_lt hp
  constructor
  · exact ⟨ha, sumPos, hb, sumOrder, dl, loCap, sumCap⟩
  · exact ⟨sumPos, hc, sumOrder, hd, dr, sumCap, hiCap⟩

private theorem size_bound {s : Cell} {K : Nat} (h : Good K s) (hp : s.product < K) :
    s.size ≤ 2*K := by
  have hx : 0 < s.a+s.c := by have := h.ha; omega
  have hy : 0 < s.b+s.d := by have := h.ha; have := h.hb; omega
  have h₁ := Nat.le_mul_of_pos_right (s.a+s.c) hy
  have h₂ := Nat.le_mul_of_pos_left (s.b+s.d) hx
  unfold product at hp
  unfold size
  omega

end Cell

inductive Tree where
  | leaf (s : Cell)
  | node (m : Ray) (left right : Tree)

def build (K : Nat) (refine : Cell → Bool) : Nat → Cell → Tree
  | 0, s => .leaf s
  | f+1, s =>
    if s.product < K ∧ refine s = true then
      .node s.mid (build K refine f s.left) (build K refine f s.right)
    else .leaf s

def Tree.leaves : Tree → List Cell
  | .leaf s => [s]
  | .node _ l r => l.leaves ++ r.leaves

def Tree.insertions : Tree → List Ray
  | .leaf _ => []
  | .node m l r => m :: (l.insertions ++ r.insertions)

def menu (s : Cell) (tree : Tree) : List Ray := s.lo :: s.hi :: tree.insertions

private theorem lift_left (s : Cell) (l r : Tree) {v : Ray} (h : v ∈ menu s.left l) :
    v ∈ menu s (.node s.mid l r) := by
  simp only [menu, Tree.insertions, List.mem_cons, List.mem_append] at *
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem lift_right (s : Cell) (l r : Tree) {v : Ray} (h : v ∈ menu s.right r) :
    v ∈ menu s (.node s.mid l r) := by
  simp only [menu, Tree.insertions, List.mem_cons, List.mem_append] at *
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Every covered target reaches an actual stopped leaf whose endpoints occur
in the list of initial endpoints and inserted mediants. The budget condition
excludes a spuriously truncated active leaf. -/
theorem covering_leaf (K : Nat) (refine : Cell → Bool) (p q : Nat) (f : Nat) (s : Cell)
    (good : Cell.Good K s) (target : s.Covers p q) (fuel : 2*K+1 ≤ s.size+f) :
    ∃ t ∈ (build K refine f s).leaves, Cell.Good K t ∧ t.Covers p q ∧
      (K ≤ t.product ∨ refine t = false) ∧
      t.lo ∈ menu s (build K refine f s) ∧ t.hi ∈ menu s (build K refine f s) := by
  induction f generalizing s with
  | zero =>
    have stop : K ≤ s.product := by
      by_cases hh : s.product < K
      · have := Cell.size_bound good hh
        omega
      · omega
    exact ⟨s, by simp [build, Tree.leaves], good, target, Or.inl stop,
      by simp [build, menu], by simp [build, menu]⟩
  | succ f ih =>
    by_cases en : s.product < K ∧ refine s = true
    · simp only [build, ite_eq_left en, Tree.leaves, List.mem_append]
      obtain ⟨gl,gr⟩ := Cell.children good en.1
      have ha := good.ha
      have hc := good.hc
      by_cases side : (s.a+s.c)*p ≤ (s.b+s.d)*q
      · have ct : s.left.Covers p q := ⟨target.1,side⟩
        have fl : 2*K+1 ≤ s.left.size+f := by
          simp only [Cell.left, Cell.size] at *
          omega
        obtain ⟨t,ht,gt,tt,st,lo,hi⟩ := ih s.left gl ct fl
        exact ⟨t,Or.inl ht,gt,tt,st,lift_left _ _ _ lo,lift_left _ _ _ hi⟩
      · have ct : s.right.Covers p q := ⟨Nat.le_of_lt (Nat.lt_of_not_ge side),target.2⟩
        have fr : 2*K+1 ≤ s.right.size+f := by
          simp only [Cell.right, Cell.size] at *
          omega
        obtain ⟨t,ht,gt,tt,st,lo,hi⟩ := ih s.right gr ct fr
        exact ⟨t,Or.inr ht,gt,tt,st,lift_right _ _ _ lo,lift_right _ _ _ hi⟩
    · have stopped : K ≤ s.product ∨ refine s = false := by
        by_cases hp : s.product < K
        · right
          cases h : refine s <;> simp_all
        · exact Or.inl (by omega)
      simp only [build, ite_eq_right en, Tree.leaves]
      exact ⟨s, by simp, good, target, stopped, by simp [menu], by simp [menu]⟩

def root : Cell := ⟨1,1,1,2⟩
def sparseRefine (K : Nat) (s : Cell) : Bool := decide (s.a*s.c*(s.a+s.c) < K)
def sparseTree (K : Nat) : Tree := build K (sparseRefine K) (2*K+1) root
def sparseMenu (K : Nat) : List Ray := menu root (sparseTree K)

/-- A finite, factor-independent menu covers every rational target in [1,2].
The leaf supplies precisely the stopping disjunction used by SparseCells.prune. -/
theorem balanced_cover {K p q : Nat} (hK : 2 ≤ K) (hl : q ≤ p) (hr : p ≤ 2*q) :
    ∃ t ∈ (sparseTree K).leaves, Cell.Good K t ∧ t.Covers p q ∧
      (K ≤ t.a*t.c*(t.a+t.c) ∨ K ≤ t.product) ∧
      t.lo ∈ sparseMenu K ∧ t.hi ∈ sparseMenu K := by
  have good : Cell.Good K root := by
    constructor <;> simp [root] <;> omega
  have target : root.Covers p q := by simpa [root,Cell.Covers] using And.intro hl hr
  obtain ⟨t,ht,gt,tt,st,lo,hi⟩ := covering_leaf K (sparseRefine K) p q (2*K+1)
    root good target (by omega)
  refine ⟨t,ht,gt,tt,?_,lo,hi⟩
  rcases st with h | h
  · exact Or.inr h
  · exact Or.inl (by simpa [sparseRefine] using h)

end Antiprime.SparseTree
