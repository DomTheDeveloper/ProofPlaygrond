import RSAMap.PatternQuestions
import Research.UnboundedInputs
import Research.SquareCollisionCount

/-!
# Exact square-collision counting on odd semiprimes

Byline: Dom the Developer

A single deterministic finite-control machine receives the canonical binary
encoding of N. Its left output is the exact binary count of ordered residue
pairs whose squares coincide modulo N. The right output is empty.
-/

namespace Research.SquareCollisionQuestion

open RSAMap.MachineModel RSAMap.PatternQuestions

/-- The input contains the product alone. The primes witness the promise. -/
def inputs : Domain := fun input => Canonical input ∧
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q < p ∧ decode input = p*q

/-- The subfamily N = 3p already gives arbitrarily long admitted inputs. -/
theorem inputs_unbounded : DomainUnbounded inputs := by
  intro bound
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (max 4 (2^bound))
  have hlower := Nat.le_max_left 4 (2^bound)
  have hpow := Nat.le_max_right 4 (2^bound)
  obtain ⟨bits, hc, hd⟩ := UnboundedInputs.exists_canonical_encoding (p*3) (by omega)
  refine ⟨bits, ⟨hc, p, 3, hp, Nat.prime_three, by decide, by omega, hd⟩, ?_⟩
  have hu := decode_lt_pow_length bits
  rw [hd] at hu
  by_contra h
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bits.length ≤ bound)
  omega

private theorem equal_bits_of_length_decode (xs ys : List Bool)
    (hl : xs.length = ys.length) (hd : decode xs = decode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases x <;> cases y <;> simp [decode] at hd ⊢ <;> first | exact ih ys hl (by omega) | omega

private theorem canonical_unique {xs ys : List Bool}
    (hx : Canonical xs) (hy : Canonical ys) (h : decode xs = decode ys) : xs = ys := by
  apply equal_bits_of_length_decode _ _ _ h
  rw [RSAMap.Goals.canonical_length_eq_bitLength hx,
    RSAMap.Goals.canonical_length_eq_bitLength hy, h]

/-- Two-output convention for a one-value answer. The positive count is
encoded canonically on the left. -/
def output : Specification := fun input left right =>
  Canonical left ∧ right = [] ∧
    ∃ h : decode input ≠ 0, decode left = @SquareCollisionCount.count (decode input) ⟨h⟩

/-- OPEN. A uniform machine must halt with this output in a polynomial
number of steps in the input bit length on every admitted input. -/
def PolynomialSquareCollisionCounting : Prop := HasPolynomialMethod inputs output

theorem output_exists {input : List Bool} (hi : inputs input) :
    ∃ left right, output input left right := by
  obtain ⟨_, p, q, hp, hq, _, _, hn⟩ := hi
  have nz : decode input ≠ 0 := hn ▸ Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  let : NeZero (decode input) := ⟨nz⟩
  have positive : 0 < SquareCollisionCount.count (decode input) :=
    Fintype.card_pos_iff.mpr ⟨⟨(0,0),rfl⟩⟩
  obtain ⟨left, hc, hd⟩ := UnboundedInputs.exists_canonical_encoding _ positive
  exact ⟨left, [], hc, rfl, nz, hd⟩

/-- Any two valid outputs for the same input agree bit for bit on both tapes. -/
theorem output_unique {input l r l' r' : List Bool}
    (h : output input l r) (h' : output input l' r') : l = l' ∧ r = r' := by
  obtain ⟨hl, rfl, _, hd⟩ := h
  obtain ⟨hl', rfl, _, hd'⟩ := h'
  exact ⟨canonical_unique hl hl' (hd.trans hd'.symm), rfl⟩

end Research.SquareCollisionQuestion

#print axioms Research.SquareCollisionQuestion.inputs_unbounded
#print axioms Research.SquareCollisionQuestion.output_exists
#print axioms Research.SquareCollisionQuestion.output_unique
