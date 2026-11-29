module
public import Lean
public section
namespace PascalBit

/-- The half-row identity is supplied by the earlier balanced Pascal-row theorem. -/
theorem firstBit {p q C : Nat} (pOdd : p%2=1) (row : 2*C+q=2*p+1) :
    C%2=1 ↔ q%4=1 := by omega

theorem bothOne {p q C : Nat} (po : p%2=1) (row : 2*C+q=2*p+1)
    (product : (p*q)%4=1) : C%2=1 ↔ p%4=1 ∧ q%4=1 := by
  rw [firstBit po row]
  constructor
  · intro h
    have s : (p*q)%4 = p%4 := by rw [Nat.mul_mod,h]; simp
    exact ⟨s.symm.trans product,h⟩
  · exact And.right

theorem cancelOffset (s x y : Bool) : (s ^^ x) ^^ (s ^^ y) = x ^^ y := by
  cases s <;> cases x <;> cases y <;> rfl

/-- Distinct possible smaller divisors give distinct starting points for prime intervals. -/
theorem quotientStrict {A x y : Nat} (hx : 0 < x) (xy : x < y) (sq : y*y ≤ A) :
    A/y < A/x := by
  have hy : 0 < y := by omega
  have yk : y ≤ A/y := (Nat.le_div_iff_mul_le hy).2 sq
  change A/y + 1 ≤ A/x
  apply (Nat.le_div_iff_mul_le hx).2
  calc
    (A/y+1)*x = (A/y)*x+x := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (A/y)*x + A/y := Nat.add_le_add_left (by omega) _
    _ = (A/y)*(x+1) := (Nat.mul_succ _ _).symm
    _ ≤ (A/y)*y := Nat.mul_le_mul_left _ xy
    _ ≤ A := Nat.div_mul_le_self A y

inductive Tree (I : Type) where
  | leaf : Bool → Tree I
  | branch : I → Tree I → Tree I → Tree I

def Tree.eval {I X : Type} (bits : X → I → Bool) : Tree I → X → Bool
  | .leaf b, _ => b
  | .branch i z o, x => if bits x i then o.eval bits x else z.eval bits x

def Tree.path {I X : Type} (bits : X → I → Bool) : Tree I → X → List (I × Bool)
  | .leaf _, _ => []
  | .branch i z o, x =>
    let b := bits x i
    (i,b)::(if b then o.path bits x else z.path bits x)

def Matches {I X : Type} (bits : X → I → Bool) (path : List (I × Bool)) (x : X) : Prop :=
  ∀ v ∈ path, bits x v.1 = v.2

theorem reachesOwnLeaf {I X : Type} (bits : X → I → Bool) (t : Tree I) (x : X) :
    Matches bits (t.path bits x) x := by
  induction t with
  | leaf b => simp [Matches,Tree.path]
  | branch i z o iz io =>
    cases h : bits x i <;> simp_all [Matches,Tree.path]

theorem sameLeaf {I X : Type} (bits : X → I → Bool) (t : Tree I) (x y : X)
    (h : Matches bits (t.path bits x) y) : t.eval bits y=t.eval bits x := by
  induction t with
  | leaf b => rfl
  | branch i z o iz io =>
    cases hx : bits x i
    · simp only [Tree.path,hx,Bool.false_eq_true,ite_false] at h
      have hy := h (i,false) (by simp)
      have sub : Matches bits (z.path bits x) y := fun v hv => h v (by simp [hv])
      simpa [Tree.eval,hx,hy] using iz sub
    · simp only [Tree.path,hx,ite_true] at h
      have hy := h (i,true) (by simp)
      have sub : Matches bits (o.path bits x) y := fun v hv => h v (by simp [hv])
      simpa [Tree.eval,hx,hy] using io sub

/-- Every exact adaptive tree for a dispersed bit supplies a bounded list for
    the word on the same transcript and with the same queried positions. -/
theorem leafList {I X W : Type} (bits : X → I → Bool) (valid : X → Prop)
    (word : X → W) (label : W → Bool) (L : Nat) (t : Tree I)
    (disperse : ∀ path b, (∀ y, valid y → Matches bits path y → label (word y)=b) →
      ∃ ws : List W, ws.length≤L ∧ ∀ y, valid y → Matches bits path y → word y ∈ ws)
    (correct : ∀ y, valid y → t.eval bits y = label (word y)) (x : X) :
    ∃ ws : List W, ws.length≤L ∧
      ∀ y, valid y → Matches bits (t.path bits x) y → word y ∈ ws := by
  apply disperse (t.path bits x) (t.eval bits x)
  intro y vy near
  exact (correct y vy).symm.trans (sameLeaf bits t x y near)

#print axioms firstBit
#print axioms bothOne
#print axioms cancelOffset
#print axioms quotientStrict
#print axioms reachesOwnLeaf
#print axioms sameLeaf
#print axioms leafList
end PascalBit
