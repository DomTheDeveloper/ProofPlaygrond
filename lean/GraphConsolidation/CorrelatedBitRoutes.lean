import Std

set_option autoImplicit false

/-!
# Correlated bit routes: exact local representation and numeric decoding

Byline: Dom the Developer

Checked claims: exact two assignments for distinct factor words on original
product-bit vertices; unique pivot completions; pairwise correlation necessity;
retained-label sum and exact numeric decoding; arithmetic search certificates.
Prime squares have one distinct output.

OPEN: fast deterministic construction of these labels from N alone.
The representation constructors use supplied factors. Assignment traces are
not asserted to be two distinct ordinary topological vertex paths.
-/


-- Module: GraphBitRouteCore

/-!
# Prime arithmetic for the exact two-path theorem

Byline: Dom the Developer

This standard-library-only file proves existence and uniqueness of a factor
certificate, not a polynomial-time method for finding that certificate.
`IsPrime` is the usual divisor definition. Its Euclid property is proved below,
not included as an extra assumption. Prime squares are included.
-/

namespace GraphBitRouteCore

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Semiprimes include squares of primes. -/
def IsSemiprime (N : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p * q = N

/-- Sorting removes the irrelevant symmetry `(p,q)` versus `(q,p)`. -/
def CanonicalFactors (N : Nat) (pq : Nat × Nat) : Prop :=
  IsPrime pq.1 ∧ IsPrime pq.2 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = N

theorem prime_irreducible {p : Nat} (hp : IsPrime p)
    (a b : Nat) (h : p = a * b) : a = 1 ∨ b = 1 := by
  rcases hp.2 a ⟨b, h⟩ with ha | ha
  · exact Or.inl ha
  · have he : p * 1 = p * b := by simpa [ha] using h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he).symm

/-- Euclid's lemma, derived from the divisor definition using gcd. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · have hb : p ∣ Nat.gcd (p * b) (a * b) :=
      Nat.dvd_gcd ⟨b, rfl⟩ hab
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hb
    exact Or.inr hb
  · have ha := Nat.gcd_dvd_right p a
    rw [hg] at ha
    exact Or.inl ha

theorem factor_options {p q a b : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (he : p * q = a * b) : a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  have hd : p ∣ a * b := ⟨q, he.symm⟩
  have hpos : 0 < p := by have := hp.1; omega
  rcases prime_dvd_mul hp hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hq' : q = k * b :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq k b hq' with h | h
    · subst k; simp at hk; omega
    · subst b; simp at he; omega
  · have hq' : q = a * k :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq a k hq' with h | h
    · exact Or.inl h
    · subst k; simp at hq'; omega

/-- Every ordered proper factor pair of a semiprime is the same pair.
Unlike a squarefree-only statement, this allows `p = q`. -/
theorem ordered_factor_unique {p q u v : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≤ q)
    (hu : 1 < u) (huv : u ≤ v) (he : p * q = u * v) :
    u = p ∧ v = q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  rcases factor_options hp hq he with h | h | h | h
  · omega
  · subst u
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hpp he).symm⟩
  · subst u
    have h' : q * p = q * v := by rw [Nat.mul_comm q p]; exact he
    have hh := Nat.eq_of_mul_eq_mul_left hqq h'
    omega
  · have h' : (p * q) * 1 = (p * q) * v := by simpa [h] using he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) h'
    omega

theorem canonical_factors_unique {N : Nat} {a b : Nat × Nat}
    (ha : CanonicalFactors N a) (hb : CanonicalFactors N b) : a = b := by
  have h := ordered_factor_unique ha.1 ha.2.1 ha.2.2.1
    hb.1.1 hb.2.2.1 (ha.2.2.2.trans hb.2.2.2.symm)
  exact Prod.ext h.1.symm h.2.symm

theorem canonical_factors_exist {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq := by
  obtain ⟨p, q, hp, hq, he⟩ := hN
  by_cases hord : p ≤ q
  · exact ⟨(p, q), hp, hq, hord, he⟩
  · exact ⟨(q, p), hq, hp, by omega, by simpa [Nat.mul_comm] using he⟩

/-- A unique certificate is an existence theorem, not an efficient selector. -/
theorem canonical_factors_exist_unique {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq ∧
      ∀ rs : Nat × Nat, CanonicalFactors N rs → rs = pq := by
  obtain ⟨pq, hpq⟩ := canonical_factors_exist hN
  exact ⟨pq, hpq, fun rs hrs => canonical_factors_unique hrs hpq⟩



end GraphBitRouteCore


-- Module: CorrelatedRoutes

/-!
# Exactly two correlated bit assignments on the original vertices

Byline: Dom the Developer

Given two distinct Boolean words, choose one EXISTING differing coordinate as
pivot. Common coordinates receive unary pins; other differing coordinates have
an XOR relation to that pivot. There are no additional Boolean variables or
vertices. The graph data are explicit, and the decoder receives only that
graph and the chosen value of its existing pivot bit.

The conclusion concerns two globally consistent assignments, or their emitted
bit sequences. It does not assert two ordinary topological paths. Constructing
the graph uses the supplied words u and v, and no N-only extraction or blind
factor-recovery algorithm is asserted here.
-/

namespace CorrelatedRoutes

abbrev Word (I : Type) := I → Bool

/-- Vertex set is exactly I. `none` means an XOR relation to the existing pivot.
There is no extra selector vertex. `parity` is ignored at pinned coordinates. -/
structure CorrelationGraph (I : Type) where
  pivot : I
  fixed : I → Option Bool
  parity : I → Bool

/-- Actual edges join differing coordinates to the existing pivot vertex.
The pivot's own parity equation is a tautology and is not a self-loop. -/
def Edge {I : Type} (G : CorrelationGraph I) (i k : I) : Prop :=
  i ≠ G.pivot ∧ k = G.pivot ∧ G.fixed i = none

/-- Build graph data from the two supplied words and a chosen pivot. -/
def makeGraph {I : Type} (u v : Word I) (j : I) : CorrelationGraph I where
  pivot := j
  fixed := fun i => if u i = v i then some (u i) else none
  parity := fun i => if u i = v i then false else u i ^^ u j

/-- The pivot is free; its self-equation is x_j XOR x_j = false. -/
def WellFormed {I : Type} (G : CorrelationGraph I) : Prop :=
  G.fixed G.pivot = none ∧ G.parity G.pivot = false

/-- Decoder uses only retained graph data and the existing pivot's chosen bit. -/
def decode {I : Type} (G : CorrelationGraph I) (pivotBit : Bool) : Word I :=
  fun i => match G.fixed i with
    | some bit => bit
    | none => G.parity i ^^ pivotBit

/-- Unary pins and binary XOR constraints on the original coordinates. -/
def Consistent {I : Type} (G : CorrelationGraph I) (x : Word I) : Prop :=
  ∀ i : I, match G.fixed i with
    | some bit => x i = bit
    | none => (x i ^^ x G.pivot) = G.parity i

private theorem xor_cancel : ∀ a b : Bool, (a ^^ b) ^^ b = a := by decide

private theorem xor_solve : ∀ a b c : Bool, (a ^^ b) = c → a = (c ^^ b) := by decide

private theorem xor_recover_changed :
    ∀ a b c d : Bool, a ≠ b → c ≠ d → ((a ^^ c) ^^ d) = b := by decide

private theorem bool_two_choices :
    ∀ a b x : Bool, a ≠ b → x = a ∨ x = b := by decide

theorem differing_pivot_exists {I : Type} (u v : Word I) (h : u ≠ v) :
    ∃ j : I, u j ≠ v j := by
  classical
  apply Classical.byContradiction
  intro hnone
  apply h
  funext i
  apply Classical.byContradiction
  intro hi
  exact hnone ⟨i, hi⟩

theorem make_graph_well_formed {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) : WellFormed (makeGraph u v j) := by
  simp [WellFormed, makeGraph, hj]

theorem decode_pivot {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) : decode G b G.pivot = b := by
  simp [decode, hG.1, hG.2]

/-- Every consistent word is completely determined by its pivot bit. -/
theorem consistent_determined_by_pivot {I : Type} (G : CorrelationGraph I)
    (x : Word I) (hx : Consistent G x) : x = decode G (x G.pivot) := by
  funext i
  have hi := hx i
  cases hfixed : G.fixed i with
  | none =>
    simp only [hfixed] at hi
    simpa [decode, hfixed] using xor_solve (x i) (x G.pivot) (G.parity i) hi
  | some bit =>
    simpa [decode, hfixed] using hi

/-- Direct propagation satisfies every retained graph constraint. -/
theorem decode_consistent {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) : Consistent G (decode G b) := by
  intro i
  have hj := decode_pivot G hG b
  cases hfixed : G.fixed i with
  | none =>
    simp only [hj]
    simp [decode, hfixed]
  | some bit => simp [decode, hfixed]

/-- Exactly one consistent completion exists for each choice of pivot bit. -/
theorem unique_completion_for_pivot {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) (b : Bool) :
    ∃ x : Word I, Consistent G x ∧ x G.pivot = b ∧
      ∀ y : Word I, Consistent G y → y G.pivot = b → y = x := by
  refine ⟨decode G b, decode_consistent G hG b, decode_pivot G hG b, ?_⟩
  intro y hy hyj
  have he := consistent_determined_by_pivot G y hy
  simpa [hyj] using he

theorem equal_pivot_forces_equal_words {I : Type} (G : CorrelationGraph I)
    {x y : Word I} (hx : Consistent G x) (hy : Consistent G y)
    (hxy : x G.pivot = y G.pivot) : x = y := by
  calc
    x = decode G (x G.pivot) := consistent_determined_by_pivot G x hx
    _ = decode G (y G.pivot) := by rw [hxy]
    _ = y := (consistent_determined_by_pivot G y hy).symm

theorem two_decodings_are_distinct {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) : decode G false ≠ decode G true := by
  intro he
  have hj := congrFun he G.pivot
  rw [decode_pivot G hG false, decode_pivot G hG true] at hj
  cases hj

/-- Decoding with u's pivot bit gives u; no copy of u is passed to the decoder. -/
theorem decode_to_u {I : Type} (u v : Word I) (j : I) :
    decode (makeGraph u v j) (u j) = u := by
  funext i
  by_cases hi : u i = v i
  · simp [decode, makeGraph, hi]
  · simp [decode, makeGraph, hi]

/-- Decoding with v's pivot bit gives v, including all differing coordinates. -/
theorem decode_to_v {I : Type} (u v : Word I) (j : I) (hj : u j ≠ v j) :
    decode (makeGraph u v j) (v j) = v := by
  funext i
  by_cases hi : u i = v i
  · simp [decode, makeGraph, hi]
  · simpa [decode, makeGraph, hi] using
      xor_recover_changed (u i) (v i) (u j) (v j) hi hj

/-- Exactness: the complete assignment set is {u,v}; there are no mixed words. -/
theorem consistent_iff_two_words {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) (x : Word I) :
    Consistent (makeGraph u v j) x ↔ x = u ∨ x = v := by
  have hG := make_graph_well_formed u v j hj
  constructor
  · intro hx
    have he := consistent_determined_by_pivot (makeGraph u v j) x hx
    change x = decode (makeGraph u v j) (x j) at he
    rcases bool_two_choices (u j) (v j) (x j) hj with hu | hv
    · rw [hu, decode_to_u] at he
      exact Or.inl he
    · rw [hv, decode_to_v u v j hj] at he
      exact Or.inr he
  · intro hx
    rcases hx with hu | hv
    · rw [hu]
      have h := decode_consistent (makeGraph u v j) hG (u j)
      simpa [decode_to_u] using h
    · rw [hv]
      have h := decode_consistent (makeGraph u v j) hG (v j)
      simpa [decode_to_v u v j hj] using h

def ExactlyTwoAssignments {I : Type} (G : CorrelationGraph I) : Prop :=
  ∃ x y : Word I,
    x ≠ y ∧ Consistent G x ∧ Consistent G y ∧
      ∀ z : Word I, Consistent G z → z = x ∨ z = y

/-- Any graph with a free existing pivot has exactly two assignments. -/
theorem exactly_two_assignments {I : Type} (G : CorrelationGraph I)
    (hG : WellFormed G) : ExactlyTwoAssignments G := by
  refine ⟨decode G false, decode G true, two_decodings_are_distinct G hG,
    decode_consistent G hG false, decode_consistent G hG true, ?_⟩
  intro z hz
  have he := consistent_determined_by_pivot G z hz
  cases hb : z G.pivot with
  | false => exact Or.inl (by simpa [hb] using he)
  | true => exact Or.inr (by simpa [hb] using he)

/-- Every pair of distinct words has an exact graph on its original positions. -/
theorem every_distinct_pair_has_exact_representation {I : Type} (u v : Word I)
    (huv : u ≠ v) : ∃ j : I,
      WellFormed (makeGraph u v j) ∧
      ExactlyTwoAssignments (makeGraph u v j) ∧
      ∀ x : Word I, Consistent (makeGraph u v j) x ↔ x = u ∨ x = v := by
  obtain ⟨j, hj⟩ := differing_pivot_exists u v huv
  have hG := make_graph_well_formed u v j hj
  exact ⟨j, hG, exactly_two_assignments _ hG, consistent_iff_two_words u v j hj⟩

/-- Read decoded coordinates in any supplied order. This is an emission
sequence, not an ordinary topological graph path. -/
def emitAlong {I : Type} (G : CorrelationGraph I) (b : Bool)
    (order : List I) : List Bool := order.map (decode G b)

theorem emit_along_u {I : Type} (u v : Word I) (j : I) (order : List I) :
    emitAlong (makeGraph u v j) (u j) order = order.map u := by
  simp [emitAlong, decode_to_u]

theorem emit_along_v {I : Type} (u v : Word I) (j : I)
    (hj : u j ≠ v j) (order : List I) :
    emitAlong (makeGraph u v j) (v j) order = order.map v := by
  simp [emitAlong, decode_to_v u v j hj]

/-- Canonical full-word emission, on exactly the width-many original vertices. -/
def fullSequence {width : Nat} (G : CorrelationGraph (Fin width))
    (b : Bool) : List Bool := List.ofFn (decode G b)

theorem full_sequence_length {width : Nat} (G : CorrelationGraph (Fin width))
    (b : Bool) : (fullSequence G b).length = width := by
  simp [fullSequence]

theorem full_sequence_u {width : Nat} (u v : Word (Fin width)) (j : Fin width) :
    fullSequence (makeGraph u v j) (u j) = List.ofFn u := by
  simp [fullSequence, decode_to_u]

theorem full_sequence_v {width : Nat} (u v : Word (Fin width))
    (j : Fin width) (hj : u j ≠ v j) :
    fullSequence (makeGraph u v j) (v j) = List.ofFn v := by
  simp [fullSequence, decode_to_v u v j hj]

theorem full_sequences_distinct {width : Nat} (G : CorrelationGraph (Fin width))
    (hG : WellFormed G) : fullSequence G false ≠ fullSequence G true := by
  intro he
  have hget := congrArg (fun xs : List Bool => xs[G.pivot.val]?) he
  have hbits : decode G false G.pivot = decode G true G.pivot := by
    simpa [fullSequence, G.pivot.isLt] using hget
  rw [decode_pivot G hG false, decode_pivot G hG true] at hbits
  cases hbits


end CorrelatedRoutes


-- Module: ProductBitGraph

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
    (hp : GraphBitRouteCore.IsPrime p) (hq : GraphBitRouteCore.IsPrime q) (hpq : p ≠ q) :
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
    (hp : GraphBitRouteCore.IsPrime p) (hq : GraphBitRouteCore.IsPrime q) :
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


end ProductBitGraph


-- Module: PairwiseSplicing

/-!
# Pairwise splicing and necessary correlation across cuts

Byline: Dom the Developer

The variables are the original coordinates of a word. A fixed system contains
unary constraints and binary constraints on specified edges; satisfaction has
no extra global acceptance predicate and no auxiliary variables outside this
index type. The edge relation need not be symmetric and the index type need
not be finite.

If two words satisfy the system, whole groups of differing coordinates can be
switched between the words whenever no binary edge joins different groups of
differing coordinates. Common coordinates cannot transmit this distinction.
Consequently, a system whose solutions are exactly two distinct words must
cross every nontrivial cut of their differing coordinates.

This is an assignment theorem, not a claim about ordinary graph-walk counts,
factoring algorithms, or the cost of constructing a constraint system from N.
No finite graph edge-count theorem is asserted here.
-/

namespace PairwiseSplicing

universe u

/-- Satisfaction reads one variable in each unary predicate and two in each
binary predicate. The constraint data are fixed independently of the tested word. -/
def Satisfies {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (word : I → Bool) : Prop :=
  (∀ i, unary i (word i)) ∧
    ∀ i j, edge i j → binary i j (word i) (word j)

/-- True selects the first word and false selects the second. -/
def splice {I : Type u} (mask : I → Bool) (first second : I → Bool) : I → Bool :=
  fun i => if mask i then first i else second i

/-- Only edges whose two endpoints differ between the words need a shared
selection bit. Edges touching common coordinates impose no mask condition. -/
def NoDifferingEdgeSplit {I : Type u}
    (edge : I → I → Prop) (first second : I → Bool) (mask : I → Bool) : Prop :=
  ∀ i j, edge i j → first i ≠ second i → first j ≠ second j → mask i = mask j

/-- Every unary constraint survives arbitrary coordinatewise splicing. -/
theorem splice_satisfies_unary {I : Type u}
    (unary : I → Bool → Prop) (first second : I → Bool)
    (hfirst : ∀ i, unary i (first i)) (hsecond : ∀ i, unary i (second i))
    (mask : I → Bool) : ∀ i, unary i (splice mask first second i) := by
  intro i
  cases hm : mask i with
  | false => simpa [splice, hm] using hsecond i
  | true => simpa [splice, hm] using hfirst i

/-- A binary constraint also survives if two differing endpoints are never
selected from opposite words. A common endpoint needs no such condition. -/
theorem splice_satisfies_binary {I : Type u}
    (edge : I → I → Prop) (binary : I → I → Bool → Bool → Prop)
    (first second : I → Bool)
    (hfirst : ∀ i j, edge i j → binary i j (first i) (first j))
    (hsecond : ∀ i j, edge i j → binary i j (second i) (second j))
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    ∀ i j, edge i j →
      binary i j (splice mask first second i) (splice mask first second j) := by
  intro i j he
  by_cases hi : first i = second i
  · cases hmj : mask j with
    | false => simpa [splice, hi, hmj] using hsecond i j he
    | true => simpa [splice, hi, hmj] using hfirst i j he
  · by_cases hj : first j = second j
    · cases hmi : mask i with
      | false => simpa [splice, hj, hmi] using hsecond i j he
      | true => simpa [splice, hj, hmi] using hfirst i j he
    · have hm : mask i = mask j := hmask i j he hi hj
      cases hmj : mask j with
      | false => simpa [splice, hm, hmj] using hsecond i j he
      | true => simpa [splice, hm, hmj] using hfirst i j he

/-- The general pairwise splicing theorem. -/
theorem splice_satisfies {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hfirst : Satisfies unary edge binary first)
    (hsecond : Satisfies unary edge binary second)
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    Satisfies unary edge binary (splice mask first second) := by
  exact ⟨splice_satisfies_unary unary first second hfirst.1 hsecond.1 mask,
    splice_satisfies_binary edge binary first second hfirst.2 hsecond.2 mask hmask⟩

/-- The mask actually uses both words on coordinates where they differ. -/
def NontrivialOnDifferences {I : Type u}
    (first second : I → Bool) (mask : I → Bool) : Prop :=
  ∃ i j, first i ≠ second i ∧ first j ≠ second j ∧
    mask i = true ∧ mask j = false

/-- A nontrivial splice is a third word, distinct from both original words. -/
theorem nontrivial_splice_ne_both {I : Type u}
    (first second : I → Bool) (mask : I → Bool)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    splice mask first second ≠ first ∧ splice mask first second ≠ second := by
  obtain ⟨i, j, hi, hj, hmi, hmj⟩ := hnontrivial
  constructor
  · intro he
    have heval : second j = first j := by
      simpa [splice, hmj] using congrFun he j
    exact hj heval.symm
  · intro he
    have heval : first i = second i := by
      simpa [splice, hmi] using congrFun he i
    exact hi heval

/-- A nontrivial separator of differing coordinates creates an additional
satisfying assignment in every unary/binary system admitting the two words. -/
theorem nontrivial_separator_gives_third_solution {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hfirst : Satisfies unary edge binary first)
    (hsecond : Satisfies unary edge binary second)
    (mask : I → Bool)
    (hmask : NoDifferingEdgeSplit edge first second mask)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    ∃ word : I → Bool, Satisfies unary edge binary word ∧
      word ≠ first ∧ word ≠ second := by
  exact ⟨splice mask first second,
    splice_satisfies unary edge binary first second hfirst hsecond mask hmask,
    nontrivial_splice_ne_both first second mask hnontrivial⟩

/-- Exactly the two full assignments satisfy the local pairwise system. -/
def ExactlyTwoSolutions {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool) : Prop :=
  first ≠ second ∧ ∀ word : I → Bool,
    Satisfies unary edge binary word ↔ word = first ∨ word = second

/-- Exact-two systems have no nontrivial edge-separated splice of the
differing positions. This statement does not assume finite index sets. -/
theorem exactly_two_no_nontrivial_separator {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hexact : ExactlyTwoSolutions unary edge binary first second)
    (mask : I → Bool) (hmask : NoDifferingEdgeSplit edge first second mask) :
    ¬ NontrivialOnDifferences first second mask := by
  intro hnontrivial
  have hfirst : Satisfies unary edge binary first :=
    (hexact.2 first).2 (Or.inl rfl)
  have hsecond : Satisfies unary edge binary second :=
    (hexact.2 second).2 (Or.inr rfl)
  obtain ⟨word, hw, hwfirst, hwsecond⟩ :=
    nontrivial_separator_gives_third_solution unary edge binary first second
      hfirst hsecond mask hmask hnontrivial
  rcases (hexact.2 word).1 hw with he | he
  · exact hwfirst he
  · exact hwsecond he

/-- Every nontrivial cut of the differing coordinates is crossed by an
actual binary-constraint edge with two differing endpoints. -/
theorem exactly_two_has_crossing_edge {I : Type u}
    (unary : I → Bool → Prop) (edge : I → I → Prop)
    (binary : I → I → Bool → Bool → Prop) (first second : I → Bool)
    (hexact : ExactlyTwoSolutions unary edge binary first second)
    (mask : I → Bool)
    (hnontrivial : NontrivialOnDifferences first second mask) :
    ∃ i j, edge i j ∧ first i ≠ second i ∧ first j ≠ second j ∧
      mask i ≠ mask j := by
  apply Classical.byContradiction
  intro hnone
  have hmask : NoDifferingEdgeSplit edge first second mask := by
    intro i j he hi hj
    apply Classical.byContradiction
    intro hneq
    exact hnone ⟨i, j, he, hi, hj, hneq⟩
  exact exactly_two_no_nontrivial_separator unary edge binary first second
    hexact mask hmask hnontrivial


end PairwiseSplicing


-- Module: GraphSum

/-!
# Reading the factor sum from common/differing bit labels

Byline: Dom the Developer

These identities explain what information a pair-derived constraint graph
retains. They do not compute that information from N alone.
All bit lists below are least-significant-bit first.
-/

namespace GraphSum

def bitValue (b : Bool) : Nat := if b then 1 else 0

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: rest => bitValue b + 2 * bitsValue rest

/-- Some b identifies a common bit. None identifies a differing coordinate. -/
def commonTag (a b : Bool) : Option Bool :=
  if a = b then some a else none

def commonTags (u v : List Bool) : List (Option Bool) :=
  List.zipWith commonTag u v

def tagWeight : Option Bool → Nat
  | none => 1
  | some b => 2 * bitValue b

def tagsValue : List (Option Bool) → Nat
  | [] => 0
  | t :: rest => tagWeight t + 2 * tagsValue rest

theorem tag_weight_identity (a b : Bool) :
    tagWeight (commonTag a b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

/-- Common bits and the differing mask already determine the full factor sum. -/
theorem tags_determine_sum (u v : List Bool) (hlen : u.length = v.length) :
    tagsValue (commonTags u v) = bitsValue u + bitsValue v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b vs => simp at hlen
  | cons a us ih =>
      cases v with
      | nil => simp at hlen
      | cons b vs =>
          have htail : us.length = vs.length := by simpa using hlen
          have hrec := ih vs htail
          change tagWeight (commonTag a b) +
              2 * tagsValue (commonTags us vs) =
            bitValue a + 2 * bitsValue us + (bitValue b + 2 * bitsValue vs)
          rw [tag_weight_identity, hrec]
          omega

/-- The quadratic discriminant identity, with ordinary signed subtraction. -/
theorem sum_product_discriminant (p q : Int) :
    (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) := by
  grind

/-- Equal sum and product determine the unordered pair over the integers. -/
theorem sum_product_determine_pair {p q x y : Int}
    (hsum : x + y = p + q) (hprod : x * y = p * q) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  have hz : (x - p) * (x - q) = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with hp | hq
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem sum_product_determine_ordered_pair {p q x y : Int}
    (hpq : p ≥ q) (hxy : x ≥ y)
    (hsum : x + y = p + q) (hprod : x * y = p * q) :
    x = p ∧ y = q := by
  rcases sum_product_determine_pair hsum hprod with h | h
  · exact h
  · omega

/-- Exact root formulas once a nonnegative difference is supplied. -/
theorem recover_from_sum_and_difference (p q : Int) :
    ((p + q) + (p - q)) / 2 = p ∧
    ((p + q) - (p - q)) / 2 = q := by
  omega

theorem sqrt_square (d : Nat) : Nat.sqrt (d * d) = d := by
  have hle := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (d * d))
  have hlt := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (d * d))
  omega

/-- A numeric decoder from N and the exact factor sum. -/
def recoverFromSum (N S : Nat) : Nat × Nat :=
  let D := Nat.sqrt (S * S - 4 * N)
  ((S + D) / 2, (S - D) / 2)

/-- Complete correctness of the sum decoder, with the larger factor first.
No primality assumption is needed for this algebraic identity. -/
theorem recover_from_true_sum (p q : Nat) (hpq : q ≤ p) :
    recoverFromSum (p * q) (p + q) = (p, q) := by
  have hd : q + (p - q) = p := by omega
  have hid : (p + q) * (p + q) =
      4 * (p * q) + (p - q) * (p - q) := by grind
  have hdisc : (p + q) * (p + q) - 4 * (p * q) =
      (p - q) * (p - q) := by omega
  simp only [recoverFromSum, hdisc, sqrt_square]
  apply Prod.ext <;> dsimp <;> omega

/-- The seven-bit words 11 and 7, in least-significant-bit-first order. -/
def elevenBits : List Bool := [true, true, false, true, false, false, false]
def sevenBits : List Bool := [true, true, true, false, false, false, false]

theorem example_values : bitsValue elevenBits = 11 ∧ bitsValue sevenBits = 7 := by
  decide

theorem example_graph_sum : tagsValue (commonTags elevenBits sevenBits) = 18 := by
  decide

theorem example_recovery : recoverFromSum 77 18 = (11, 7) :=
  recover_from_true_sum 11 7 (by decide)


end GraphSum


-- Module: GraphDecoder

/-!
# Recovering numeric outputs from the retained graph labels

Byline: Dom the Developer

This module joins the explicit graph representation to the exact sum decoder.
The arithmetic decoder reads only N and the graph's fixed/differing labels;
it never receives either original factor word or the graph's parity edges.
Constructing the correct graph from N efficiently remains an open obligation.
-/

namespace GraphDecoder

open CorrelatedRoutes GraphSum

def wordValue {width : Nat} (u : Word (Fin width)) : Nat :=
  bitsValue (List.ofFn u)

def retainedSum {width : Nat} (G : CorrelationGraph (Fin width)) : Nat :=
  tagsValue (List.ofFn G.fixed)

theorem fixed_labels_are_common_tags {width : Nat}
    (u v : Word (Fin width)) (j : Fin width) :
    List.ofFn (makeGraph u v j).fixed =
      commonTags (List.ofFn u) (List.ofFn v) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < width
  · simp [commonTags, hi, makeGraph, commonTag]
  · simp [commonTags, hi]

/-- The exact sum is already determined by pins and differing positions. -/
theorem retained_labels_determine_sum {width : Nat}
    (u v : Word (Fin width)) (j : Fin width) :
    retainedSum (makeGraph u v j) = wordValue u + wordValue v := by
  unfold retainedSum wordValue
  rw [fixed_labels_are_common_tags]
  exact tags_determine_sum _ _ (by simp)

/-- Decoding uses N and retained fixed/differing labels, with no parity edges. -/
def recoverFromGraph {width : Nat} (N : Nat)
    (G : CorrelationGraph (Fin width)) : Nat × Nat :=
  recoverFromSum N (retainedSum G)

theorem recover_from_graph_correct {width : Nat}
    (u v : Word (Fin width)) (j : Fin width)
    (huv : wordValue v ≤ wordValue u) :
    recoverFromGraph (wordValue u * wordValue v) (makeGraph u v j) =
      (wordValue u, wordValue v) := by
  unfold recoverFromGraph
  rw [retained_labels_determine_sum]
  exact recover_from_true_sum _ _ huv

/-- Only the retained labels matter to the arithmetic decoder. -/
theorem equal_fixed_labels_same_decoder {width : Nat} (N : Nat)
    (G H : CorrelationGraph (Fin width)) (h : G.fixed = H.fixed) :
    recoverFromGraph N G = recoverFromGraph N H := by
  simp [recoverFromGraph, retainedSum, h]


end GraphDecoder


-- Module: NumericGraphDecoder

/-!
# From retained bit-graph labels to the actual natural factors

Byline: Dom the Developer

The bit-reconstruction theorem connects the numeric values of original factor
words to their natural numbers. The final theorem composes that reconstruction
with the graph-label sum identity and exact sum/product decoder.

The decoder reads only N and retained graph labels. The graph construction
explicitly uses the supplied factors; no N-only label extraction is proved.
-/

namespace NumericGraphDecoder

open CorrelatedRoutes GraphSum GraphDecoder ProductBitGraph

theorem bit_value_low_bit (m : Nat) : bitValue (m.testBit 0) = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hz | ho
  · simp [bitValue, Nat.testBit_zero, hz]
  · simp [bitValue, Nat.testBit_zero, ho]

/-- The first w bits reconstruct exactly the residue modulo 2^w. -/
theorem bits_value_of_test_bits (w m : Nat) :
    bitsValue (List.ofFn (fun i : Fin w => m.testBit i.val)) = m % 2 ^ w := by
  induction w generalizing m with
  | zero => simp [bitsValue, Nat.mod_one]
  | succ w ih =>
    rw [List.ofFn_succ]
    change bitValue (m.testBit 0) +
      2 * bitsValue (List.ofFn (fun i : Fin w => m.testBit (i.val + 1))) =
        m % 2 ^ (w + 1)
    have hshift : (fun i : Fin w => m.testBit (i.val + 1)) =
        (fun i : Fin w => (m / 2).testBit i.val) := by
      funext i
      exact Nat.testBit_succ m i.val
    rw [hshift, ih, bit_value_low_bit]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]

/-- A word wide enough to hold m reconstructs m exactly. -/
theorem word_value_test_bits {w m : Nat} (hm : m < 2 ^ w) :
    wordValue (fun i : Fin w => m.testBit i.val) = m := by
  unfold wordValue
  rw [bits_value_of_test_bits, Nat.mod_eq_of_lt hm]

theorem product_word_value {N m : Nat} (hm : m < 2 ^ width N) :
    wordValue (bits N m) = m :=
  word_value_test_bits hm

/-- All fixed/differing labels of the product-bit graph retain the true sum.
No differing-pivot condition is needed, so equal factors are included. -/
theorem retained_product_graph_sum {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (j : Position (p * q)) :
    retainedSum (makeProductGraph p q j).constraints = p + q := by
  have hfit := factors_fit_product_width hp hq
  change retainedSum (makeGraph (bits (p * q) p) (bits (p * q) q) j) = p + q
  rw [retained_labels_determine_sum,
    product_word_value hfit.1, product_word_value hfit.2]

/-- Complete numeric reconstruction from the retained graph, larger factor first.
The result holds for every pivot, including equal factors and pinned pivots. -/
theorem recover_product_graph {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : q ≤ p) (j : Position (p * q)) :
    recoverFromGraph (p * q) (makeProductGraph p q j).constraints = (p, q) := by
  unfold recoverFromGraph
  rw [retained_product_graph_sum hp hq j]
  exact recover_from_true_sum p q hpq

theorem recover_prime_product_graph {p q : Nat}
    (hp : GraphBitRouteCore.IsPrime p) (hq : GraphBitRouteCore.IsPrime q)
    (hpq : q ≤ p) (j : Position (p * q)) :
    recoverFromGraph (p * q) (makeProductGraph p q j).constraints = (p, q) :=
  recover_product_graph (by have := hp.1; omega) (by have := hq.1; omega) hpq j

theorem example_recover_143 :
    recoverFromGraph 143 (makeProductGraph 13 11 ⟨1, by decide⟩).constraints =
      (13, 11) :=
  recover_product_graph (by decide) (by decide) (by decide) ⟨1, by decide⟩

theorem example_recover_square :
    recoverFromGraph 9 (makeProductGraph 3 3 ⟨0, by decide⟩).constraints = (3, 3) :=
  recover_product_graph (by decide) (by decide) (by decide) ⟨0, by decide⟩


end NumericGraphDecoder


-- Module: SearchCertificates

/-!
# Arithmetic facts used by the bounded N-only bit search

Byline: Dom the Developer

These are general number-theoretic proofs of the two terminal certificates and
of sound pruning conditions. They are not a verification of Python execution
or a bound on the number of recursive search calls.
-/

namespace SearchCertificates

open GraphBitRouteCore

def ProperPair (N : Nat) (ab : Nat × Nat) : Prop :=
  1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N

/-- A semiprime has precisely its two ordered nontrivial factor certificates,
which coincide for a prime square. -/
theorem proper_pair_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (a b : Nat) :
    ProperPair (p * q) (a, b) ↔
      (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  change (1 < a ∧ 1 < b ∧ a * b = p * q) ↔ _
  constructor
  · rintro ⟨ha, hb, he⟩
    have hpp : 0 < p := by have := hp.1; omega
    have hqq : 0 < q := by have := hq.1; omega
    rcases factor_options hp hq he.symm with h | h | h | h
    · omega
    · subst a
      exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hpp he⟩
    · subst a
      have he' : q * b = q * p := by simpa [Nat.mul_comm p q] using he
      exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hqq he'⟩
    · have he' : (p * q) * b = (p * q) * 1 := by simpa [h] using he
      have hbone := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) he'
      omega
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a; subst b
      exact ⟨hp.1, hq.1, rfl⟩
    · subst a; subst b
      exact ⟨hq.1, hp.1, Nat.mul_comm q p⟩

theorem distinct_prime_pairs_give_two_certificates {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    (p, q) ≠ (q, p) ∧ ProperPair (p * q) (p, q) ∧
    ProperPair (p * q) (q, p) ∧
    ∀ ab : Nat × Nat, ProperPair (p * q) ab ↔ ab = (p, q) ∨ ab = (q, p) := by
  refine ⟨?_, ⟨hp.1, hq.1, rfl⟩, ⟨hq.1, hp.1, Nat.mul_comm q p⟩, ?_⟩
  · intro h
    exact hpq (congrArg Prod.fst h)
  · rintro ⟨a, b⟩
    simpa only [Prod.mk.injEq] using proper_pair_iff hp hq a b

theorem prime_square_has_one_certificate {p : Nat} (hp : IsPrime p)
    (ab : Nat × Nat) : ProperPair (p * p) ab ↔ ab = (p, p) := by
  rcases ab with ⟨a, b⟩
  simpa only [or_self, Prod.mk.injEq] using proper_pair_iff hp hp a b

/-- Any feasible completion lies between the partial assignment's product
bounds. A branch violating either bound cannot contain a solution. -/
theorem product_interval_filter_is_sound {a b A B p q N : Nat}
    (ha : a ≤ p) (hpA : p ≤ A) (hb : b ≤ q) (hqB : q ≤ B)
    (hprod : p * q = N) : a * b ≤ N ∧ N ≤ A * B := by
  constructor
  · simpa [hprod] using Nat.mul_le_mul ha hb
  · simpa [hprod] using Nat.mul_le_mul hpA hqB

/-- A fully known low-bit prefix fixes the corresponding product residue.
This fact alone makes no promise about higher product bits. -/
theorem low_product_residue_filter_is_sound {p q a b modulus : Nat}
    (ha : p % modulus = a % modulus) (hb : q % modulus = b % modulus) :
    (p * q) % modulus = (a * b) % modulus := by
  calc
    (p * q) % modulus = ((p % modulus) * (q % modulus)) % modulus :=
      Nat.mul_mod p q modulus
    _ = ((a % modulus) * (b % modulus)) % modulus := by rw [ha, hb]
    _ = (a * b) % modulus := (Nat.mul_mod a b modulus).symm


end SearchCertificates
