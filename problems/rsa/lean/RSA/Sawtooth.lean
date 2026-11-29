import Std
namespace RSA.Sawtooth
theorem shared_observation {α β : Type} (obs : α → β) (answer : α → Bool)
    (guess : β → Bool) (a b : α) (h : obs a = obs b) (opposite : answer a ≠ answer b) :
    guess (obs a) ≠ answer a ∨ guess (obs b) ≠ answer b := by
  by_cases ha : guess (obs a) = answer a
  · right; intro hb; exact opposite (ha.symm.trans ((congrArg guess h).trans hb))
  · exact Or.inl ha
theorem census : 47650 * 1000000 < 1421 * 33550336 ∧
    1420 * 33550336 ≤ 47650 * 1000000 := by decide
theorem upper_constant : 32 * 101 * 710^2 < 100 * 2^24 := by decide
end RSA.Sawtooth
