import RSAMap.MachineModel

/-!
# Dispatch on the low input bit

Author: Dom the Developer

The fresh start state executes the start instruction of the branch selected
by the low bit. Subsequent states run that branch's instructions with renamed
control states. This preserves exact transition counts, including a branch
that halts immediately. Empty input halts in the fresh start state.
-/

namespace Research.ParityDispatch

open RSAMap.MachineModel

private def rename {a b : Nat} (f : Fin (a + 1) → Fin (b + 1)) :
    Instruction a → Instruction b
  | .halt => .halt
  | .proceed s x y z l r => .proceed (f s) x y z l r

private abbrev size (even odd : Machine) := even.states + odd.states + 2

private def evenState (even odd : Machine) (s : Fin (even.states + 1)) :
    Fin (size even odd + 1) :=
  ⟨s.val + 1, by have := s.isLt; unfold size; omega⟩

private def oddState (even odd : Machine) (s : Fin (odd.states + 1)) :
    Fin (size even odd + 1) :=
  ⟨even.states + 2 + s.val, by have := s.isLt; unfold size; omega⟩

private def table (even odd : Machine) (s : Fin (size even odd + 1))
    (x y z : Option Bool) : Instruction (size even odd) :=
  if s.val = 0 then
    match x with
    | none => .halt
    | some false => rename (evenState even odd) (even.transition even.start x y z)
    | some true => rename (oddState even odd) (odd.transition odd.start x y z)
  else if h : s.val ≤ even.states + 1 then
    rename (evenState even odd) (even.transition ⟨s.val - 1, by omega⟩ x y z)
  else
    rename (oddState even odd) (odd.transition
      ⟨s.val - (even.states + 2), by have := s.isLt; unfold size at this; omega⟩ x y z)

/-- One finite table whose first instruction selects and executes a branch. -/
def machine (even odd : Machine) : Machine where
  states := size even odd
  start := ⟨0, by omega⟩
  transition := table even odd

private theorem even_table (even odd : Machine) (s : Fin (even.states + 1))
    (x y z : Option Bool) :
    (machine even odd).transition (evenState even odd s) x y z =
      rename (evenState even odd) (even.transition s x y z) := by
  have hs := s.isLt
  simp [machine, table, evenState, show s.val + 1 ≤ even.states + 1 by omega]

private theorem odd_table (even odd : Machine) (s : Fin (odd.states + 1))
    (x y z : Option Bool) :
    (machine even odd).transition (oddState even odd s) x y z =
      rename (oddState even odd) (odd.transition s x y z) := by
  have h₁ : ¬even.states + 2 + s.val ≤ even.states + 1 := by omega
  simp [machine, table, oddState, h₁]

private def liftConfig {src dst : Machine}
    (f : Fin (src.states + 1) → Fin (dst.states + 1)) (c : Config src) : Config dst :=
  ⟨f c.state, c.first, c.second, c.third, c.left, c.right⟩

private theorem lift_step {src dst : Machine}
    (f : Fin (src.states + 1) → Fin (dst.states + 1))
    (table_eq : ∀ s x y z, dst.transition (f s) x y z =
      rename f (src.transition s x y z)) (c : Config src) :
    step dst (liftConfig f c) = (step src c).map (liftConfig f) := by
  unfold step
  simp only [liftConfig, table_eq]
  cases src.transition c.state c.first.head? c.second.head? c.third.head? <;> rfl

private theorem lift_run {src dst : Machine}
    (f : Fin (src.states + 1) → Fin (dst.states + 1))
    (table_eq : ∀ s x y z, dst.transition (f s) x y z =
      rename f (src.transition s x y z)) {n} {a b : Config src}
    (run : Runs src n a b) :
    Runs dst n (liftConfig f a) (liftConfig f b) := by
  induction run with
  | zero => exact .zero _
  | succ first _ ih =>
    exact .succ (by rw [lift_step f table_eq, first]; rfl) ih

private theorem lift_halt {src dst : Machine}
    (f : Fin (src.states + 1) → Fin (dst.states + 1))
    (table_eq : ∀ s x y z, dst.transition (f s) x y z =
      rename f (src.transition s x y z)) {c : Config src} (halt : Halted src c) :
    Halted dst (liftConfig f c) := by
  change step src c = none at halt
  change step dst _ = none
  rw [lift_step f table_eq, halt]
  rfl

private theorem dispatch_run {src dst : Machine}
    (f : Fin (src.states + 1) → Fin (dst.states + 1))
    (table_eq : ∀ s x y z, dst.transition (f s) x y z =
      rename f (src.transition s x y z))
    {input : List Bool} (entry : dst.transition dst.start input.head? none none =
      rename f (src.transition src.start input.head? none none))
    {n : Nat} {finish : Config src} (run : Runs src n (initial src input) finish)
    (halt : Halted src finish) :
    ∃ out : Config dst, Runs dst n (initial dst input) out ∧
      Halted dst out ∧ out.left = finish.left ∧ out.right = finish.right := by
  have first : step dst (initial dst input) = (step src (initial src input)).map (liftConfig f) := by
    simp only [step, initial, List.head?_nil, entry]
    cases src.transition src.start input.head? none none <;> rfl
  cases run with
  | zero =>
    refine ⟨initial dst input, .zero _, ?_, rfl, rfl⟩
    change step src (initial src input) = none at halt
    change step dst (initial dst input) = none
    rw [first, halt]
    rfl
  | succ h rest =>
    refine ⟨liftConfig f finish, .succ ?_ (lift_run f table_eq rest),
      lift_halt f table_eq halt, rfl, rfl⟩
    rw [first, h]
    rfl

/-- On even inputs the chosen machine's exact transition count and outputs are preserved. -/
theorem run_even (even odd : Machine) {input : List Bool} {n : Nat}
    {finish : Config even} (head : input.head? = some false)
    (run : Runs even n (initial even input) finish) (halt : Halted even finish) :
    ∃ out : Config (machine even odd),
      Runs (machine even odd) n (initial (machine even odd) input) out ∧
      Halted (machine even odd) out ∧ out.left = finish.left ∧ out.right = finish.right := by
  apply dispatch_run (evenState even odd) (even_table even odd) _ run halt
  simp [machine, table, head]

/-- On odd inputs the chosen machine's exact transition count and outputs are preserved. -/
theorem run_odd (even odd : Machine) {input : List Bool} {n : Nat}
    {finish : Config odd} (head : input.head? = some true)
    (run : Runs odd n (initial odd input) finish) (halt : Halted odd finish) :
    ∃ out : Config (machine even odd),
      Runs (machine even odd) n (initial (machine even odd) input) out ∧
      Halted (machine even odd) out ∧ out.left = finish.left ∧ out.right = finish.right := by
  apply dispatch_run (oddState even odd) (odd_table even odd) _ run halt
  simp [machine, table, head]

end Research.ParityDispatch

#print axioms Research.ParityDispatch.run_even
#print axioms Research.ParityDispatch.run_odd
