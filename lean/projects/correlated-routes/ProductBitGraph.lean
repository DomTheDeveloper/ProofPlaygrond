import CorrelatedRoutes
import BitRouteCore

/-!
# Product-bit vertices with exactly the two supplied factors as accepted words

Byline: Dom the Developer

For N = p*q, vertices are exactly Fin (N.log2 + 1): one original vertex per
input bit. Every vertex retains the observed bit of N and a proposed factor
bit. Correlation constraints add labels and relations on these same vertices,
not auxiliary Boolean variables or vertices.

For ANY distinct p,q >= 2, the constructed graph accepts exactly the bounded
natural numbers p and q. Every choice of the existing pivot bit has exactly one
consistent natural-number completion. Distinct prime pairs are a corollary.

CONSTRUCTION SCOPE: makeProductGraph uses the supplied p and q to prepare its
correlation labels. The decoder of CorrelatedRoutes then uses only those graph
labels and a pivot bit. This is not an extraction of the graph from N alone.
-/

namespace ProductBitGraph

open CorrelatedRoutes

def width (N : Nat) : Nat := N.log2 + 1

abbrev Position (N : Nat) := Fin (width N)

def bits (N m : Nat) : Word (Position N) := fun i => m.testBit i.val

/-- The node set is fixed by N. Observed product bits are retained explicitly. -/
structure ProductGraph (N : Nat) where
  observed : Word (Position N)
  observed_correct : observed = bits N N
  constraints : CorrelationGraph (Position N)

/-- Both labels belong to the same original input-bit vertex. -/
def nodeState {N : Nat} (G : ProductGraph N) (candidate : Nat)
    (i : Position N) : Bool × Bool := (G.observed i, bits N candidate i)

theorem node_retains_input_bit {N : Nat} (G : ProductGraph N)
    (candidate : Nat) (i : Position N) :
    (nodeState G candidate i).1 = N.testBit i.val := by
  exact congrFun G.observed_correct i

/-- Graph construction explicitly uses both supplied factors. -/
def makeProductGraph (p q : Nat) (j : Position (p * q)) : ProductGraph (p * q) where
  observed := bits (p * q) (p * q)
  observed_correct := rfl
  constraints := makeGraph (bits (p * q) p) (bits (p * q) q) j

/-- The bound prevents different unbounded naturals with identical low bits
from counting as different accepted factors. -/
def Accepted {N : Nat} (G : ProductGraph N) (candidate : Nat) : Prop :=
  candidate < 2 ^ width N ∧ Consistent G.constraints (bits N candidate)

theorem bounded_bits_injective {w x y : Nat}
    (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hb : ∀ i : Fin w, x.testBit i.val = y.testBit i.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact hb ⟨i, hi⟩
  · have hwi : w ≤ i := by omega
    have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_of_le (by decide) hwi
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

theorem factors_fit_product_width {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p < 2 ^ width (p * q) ∧ q < 2 ^ width (p * q) := by
  have hpN : p ≤ p * q := by
    have hm := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    simpa using hm
  have hqN : q ≤ p * q := by
    have hm := Nat.mul_le_mul_right q (show 1 ≤ p by omega)
    simpa using hm
  have hN : p * q < 2 ^ width (p * q) := Nat.lt_log2_self
  exact ⟨Nat.lt_of_le_of_lt hpN hN, Nat.lt_of_le_of_lt hqN hN⟩

theorem distinct_factors_have_distinct_words {p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) :
    bits (p * q) p ≠ bits (p * q) q := by
  intro he
  have hfit := factors_fit_product_width hp hq
  exact hpq (bounded_bits_injective hfit.1 hfit.2 (fun i => congrFun he i))

theorem factor_pivot_exists {p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) :
    ∃ j : Position (p * q), bits (p * q) p j ≠ bits (p * q) q j :=
  differing_pivot_exists _ _ (distinct_factors_have_distinct_words hp hq hpq)

/-- Main numeric exactness theorem; primality is not needed. -/
theorem accepted_iff_factors {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (j : Position (p * q)) (hj : bits (p * q) p j ≠ bits (p * q) q j)
    (candidate : Nat) :
    Accepted (makeProductGraph p q j) candidate ↔ candidate = p ∨ candidate = q := by
  have hfit := factors_fit_product_width hp hq
  constructor
  · intro h
    have hword := (consistent_iff_two_words
      (bits (p * q) p) (bits (p * q) q) j hj (bits (p * q) candidate)).mp h.2
    rcases hword with he | he
    · exact Or.inl (bounded_bits_injective h.1 hfit.1 (fun i => congrFun he i))
    · exact Or.inr (bounded_bits_injective h.1 hfit.2 (fun i => congrFun he i))
  · intro h
    rcases h with he | he
    · rw [he]
      exact ⟨hfit.1, (consistent_iff_two_words _ _ j hj _).mpr (Or.inl rfl)⟩
    · rw [he]
      exact ⟨hfit.2, (consistent_iff_two_words _ _ j hj _).mpr (Or.inr rfl)⟩

theorem same_pivot_implies_same_natural {N : Nat} (G : ProductGraph N)
    {a b : Nat} (ha : Accepted G a) (hb : Accepted G b)
    (hpivot : bits N a G.constraints.pivot = bits N b G.constraints.pivot) : a = b := by
  have hword := equal_pivot_forces_equal_words G.constraints ha.2 hb.2 hpivot
  exact bounded_bits_injective ha.1 hb.1 (fun i => congrFun hword i)

def UniqueNaturalCompletion {N : Nat} (G : ProductGraph N) (pivotBit : Bool) : Prop :=
  ∃ candidate : Nat, Accepted G candidate ∧
    bits N candidate G.constraints.pivot = pivotBit ∧
    ∀ other : Nat, Accepted G other →
      bits N other G.constraints.pivot = pivotBit → other = candidate

private theorem distinct_bool_covers :
    ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by decide

/-- Each value of the existing pivot bit selects exactly one accepted natural. -/
theorem unique_natural_for_each_pivot {p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (j : Position (p * q))
    (hj : bits (p * q) p j ≠ bits (p * q) q j) (pivotBit : Bool) :
    UniqueNaturalCompletion (makeProductGraph p q j) pivotBit := by
  have hchoices := distinct_bool_covers
    (bits (p * q) p j) (bits (p * q) q j) pivotBit hj
  have hpAccepted := (accepted_iff_factors hp hq j hj p).mpr (Or.inl rfl)
  have hqAccepted := (accepted_iff_factors hp hq j hj q).mpr (Or.inr rfl)
  rcases hchoices with hpivot | hpivot
  · refine ⟨p, hpAccepted, hpivot.symm, ?_⟩
    intro other ho hob
    exact same_pivot_implies_same_natural _ ho hpAccepted (hob.trans hpivot)
  · refine ⟨q, hqAccepted, hpivot.symm, ?_⟩
    intro other ho hob
    exact same_pivot_implies_same_natural _ ho hqAccepted (hob.trans hpivot)

/-- A graph on exactly the input's bit positions exists for every distinct pair
of integers >= 2, with precisely those two accepted factors and unique pivot
completions. Its construction uses the pair, as made explicit above. -/
theorem product_bit_graph_exists {p q : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) :
    ∃ G : ProductGraph (p * q),
      WellFormed G.constraints ∧ ExactlyTwoAssignments G.constraints ∧
      (∀ candidate : Nat, Accepted G candidate ↔ candidate = p ∨ candidate = q) ∧
      (∀ pivotBit : Bool, UniqueNaturalCompletion G pivotBit) := by
  obtain ⟨j, hj⟩ := factor_pivot_exists hp hq hpq
  have hG := make_graph_well_formed (bits (p * q) p) (bits (p * q) q) j hj
  exact ⟨makeProductGraph p q j, hG, exactly_two_assignments _ hG,
    accepted_iff_factors hp hq j hj, unique_natural_for_each_pivot hp hq j hj⟩

/-- The user's distinct-prime case follows directly from the stronger theorem. -/
theorem prime_product_bit_graph_exists {p q : Nat}
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q) (hpq : p ≠ q) :
    ∃ G : ProductGraph (p * q),
      WellFormed G.constraints ∧ ExactlyTwoAssignments G.constraints ∧
      (∀ candidate : Nat, Accepted G candidate ↔ candidate = p ∨ candidate = q) ∧
      (∀ pivotBit : Bool, UniqueNaturalCompletion G pivotBit) :=
  product_bit_graph_exists (by have := hp.1; omega) (by have := hq.1; omega) hpq

/-- Equal endpoint words pin every original coordinate. -/
theorem equal_word_consistent_iff {I : Type} (u : Word I) (j : I) (x : Word I) :
    Consistent (makeGraph u u j) x ↔ x = u := by
  constructor
  · intro hx
    funext i
    have hi := hx i
    simpa [makeGraph] using hi
  · intro he
    subst x
    intro i
    simp [makeGraph]

/-- For equal words the decoder always returns the pinned word. There is no
free pivot bit and therefore no second distinct assignment. -/
theorem decode_equal_words {I : Type} (u : Word I) (j : I) (b : Bool) :
    decode (makeGraph u u j) b = u := by
  funext i
  simp [decode, makeGraph]

/-- Prime squares, and indeed all p*p with p>=2, have one accepted natural. -/
theorem square_accepted_iff {p : Nat} (hp : 2 ≤ p)
    (j : Position (p * p)) (candidate : Nat) :
    Accepted (makeProductGraph p p j) candidate ↔ candidate = p := by
  have hfit := factors_fit_product_width hp hp
  constructor
  · intro h
    have hword := (equal_word_consistent_iff
      (bits (p * p) p) j (bits (p * p) candidate)).mp h.2
    exact bounded_bits_injective h.1 hfit.1 (fun i => congrFun hword i)
  · intro he
    rw [he]
    exact ⟨hfit.1, (equal_word_consistent_iff _ j _).mpr rfl⟩

theorem square_has_exactly_one_accepted_natural {p : Nat} (hp : 2 ≤ p)
    (j : Position (p * p)) :
    ∃ candidate : Nat, Accepted (makeProductGraph p p j) candidate ∧
      ∀ other : Nat, Accepted (makeProductGraph p p j) other → other = candidate := by
  exact ⟨p, (square_accepted_iff hp j p).mpr rfl,
    fun other ho => (square_accepted_iff hp j other).mp ho⟩

/-- In the square case only the already pinned pivot value has a completion. -/
theorem square_completion_iff {p : Nat} (hp : 2 ≤ p)
    (j : Position (p * p)) (b : Bool) :
    UniqueNaturalCompletion (makeProductGraph p p j) b ↔ b = bits (p * p) p j := by
  constructor
  · rintro ⟨candidate, hc, hb, _⟩
    have he := (square_accepted_iff hp j candidate).mp hc
    subst candidate
    exact hb.symm
  · intro hb
    refine ⟨p, (square_accepted_iff hp j p).mpr rfl, hb.symm, ?_⟩
    intro other ho _
    exact (square_accepted_iff hp j other).mp ho

/-- The inclusive statement for all pairs, allowing equal factors. -/
theorem all_factor_pairs_graph_exists {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ G : ProductGraph (p * q),
      ∀ candidate : Nat, Accepted G candidate ↔ candidate = p ∨ candidate = q := by
  by_cases he : p = q
  · subst q
    let j : Position (p * p) := ⟨0, by simp [width]⟩
    refine ⟨makeProductGraph p p j, ?_⟩
    intro candidate
    simpa using square_accepted_iff hp j candidate
  · obtain ⟨G, _, _, haccepted, _⟩ := product_bit_graph_exists hp hq he
    exact ⟨G, haccepted⟩

theorem all_prime_pairs_graph_exists {p q : Nat}
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q) :
    ∃ G : ProductGraph (p * q),
      ∀ candidate : Nat, Accepted G candidate ↔ candidate = p ∨ candidate = q :=
  all_factor_pairs_graph_exists (by have := hp.1; omega) (by have := hq.1; omega)

/-- Concrete eight-vertex instance: 143 = 11*13; pivot is bit position one. -/
def example143 : ProductGraph 143 := makeProductGraph 11 13 ⟨1, by decide⟩

theorem example143_accepts (candidate : Nat) :
    Accepted example143 candidate ↔ candidate = 11 ∨ candidate = 13 :=
  accepted_iff_factors (by decide) (by decide) ⟨1, by decide⟩ (by decide) candidate

/-- All lists below use least-significant-bit-first order. -/
theorem example143_observed :
    List.ofFn example143.observed =
      [true, true, true, true, false, false, false, true] := by decide

theorem example143_decode_false :
    fullSequence example143.constraints false =
      [true, false, true, true, false, false, false, false] := by decide

theorem example143_decode_true :
    fullSequence example143.constraints true =
      [true, true, false, true, false, false, false, false] := by decide

def example9 : ProductGraph 9 := makeProductGraph 3 3 ⟨0, by decide⟩

theorem example9_accepts (candidate : Nat) : Accepted example9 candidate ↔ candidate = 3 :=
  square_accepted_iff (by decide) ⟨0, by decide⟩ candidate

#print axioms accepted_iff_factors
#print axioms unique_natural_for_each_pivot
#print axioms product_bit_graph_exists
#print axioms prime_product_bit_graph_exists
#print axioms square_accepted_iff
#print axioms all_prime_pairs_graph_exists

end ProductBitGraph
