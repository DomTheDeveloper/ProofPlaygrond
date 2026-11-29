import Std
namespace RSA.Questions
/-- Open specifications. Defining a proposition makes no assumption of its truth. -/
def UniformBitCostBound (costByWidth : Nat → Nat) : Prop :=
  ∃ C k : Nat, 0 < C ∧ ∀ b, costByWidth b ≤ C*(b+1)^k
def PolytimeFactorSpecification (eligible : Nat → Prop) (run : Nat → Nat × Nat) : Prop :=
  ∃ C k : Nat, 0 < C ∧ ∀ n, eligible n →
    1 < (run n).1 ∧ (run n).1 < n ∧ (run n).1 ∣ n ∧ (run n).2 ≤ C*(Nat.log2 n+1)^k
def CountWordAccess (eligible : Nat → Prop) (trueCount proposed width : Nat → Nat) : Prop :=
  ∀ n, eligible n → proposed n % 2^(width n) = trueCount n % 2^(width n)
def UniformCarryErrors (eligible : Nat → Prop) (errors : Nat → Nat) : Prop :=
  ∃ budget, ∀ n, eligible n → errors n ≤ budget
def StrictPrefixGain (baseline candidate : Nat → Nat) : Prop :=
  ∃ w0, ∀ w, w0 ≤ w → baseline w < candidate w
def RestorationReduction {α β : Type} (cover : α → Prop) (restorable : β → Prop)
    (encode : α → β) : Prop := ∀ I, cover I ↔ restorable (encode I)
def ObservationDetermines {α β γ : Type} (observe : α → β) (label : α → γ) : Prop :=
  ∀ a b, observe a = observe b → label a = label b
def HullLowerBoundOften (extensionComplexity lower : Nat → Nat) : Prop :=
  ∀ start, ∃ w, start ≤ w ∧ lower w ≤ extensionComplexity w
end RSA.Questions
