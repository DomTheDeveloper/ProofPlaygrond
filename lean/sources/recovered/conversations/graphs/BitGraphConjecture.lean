import Std

set_option autoImplicit false

/-!
# The Fast Unambiguous Bit-Graph Conjecture

Byline: Dom the Developer
Date: 2026-12-01 (America/Los_Angeles)
Toolchain: Lean 4.35.0; standard library only.

STATUS: The uniform polynomial-time conjecture is stated, not proved.
The supporting uniqueness, viability, branching and operational theorems below
are proved. Compiling this file does not prove the proposition named
BitMachine.FastUnambiguousBitGraphConjecture.

Input vertices are the bit positions of N. The chain's unknown output labels
encode the factors; a full computational state also includes control and memory.
The finite tape-machine model charges every local computational transition.

This standalone source contains the four modules distributed separately in the
reproducibility archive. Run: lean BitGraphConjecture.lean
-/


/- BEGIN BitRouteCore -/


/-!
# Canonical semiprime factors and bit-route uniqueness

Byline: Dom the Developer

This standard-library-only file proves existence and uniqueness of a factor
certificate, not a polynomial-time method for finding that certificate.
`IsPrime` is the usual divisor definition. Its Euclid property is proved below,
not included as an extra assumption. Prime squares are included.
-/

namespace BitRouteCore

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

/-- For positive N this is its binary length; zero is assigned width one. -/
def bitWidth (N : Nat) : Nat := N.log2 + 1

/-- One distinguished vertex for each bit of the input. -/
abbrev BitNode (N : Nat) := Fin (bitWidth N)

/-- The input-bit vertices form a directed chain. -/
def BitEdge (N : Nat) (u v : BitNode N) : Prop := v.val = u.val + 1

/-- The vertex label is the corresponding observed bit of the input N. -/
def inputBit (N : Nat) (i : BitNode N) : Bool := N.testBit i.val

theorem bit_edge_successor_unique {N : Nat} {u v w : BitNode N}
    (hv : BitEdge N u v) (hw : BitEdge N u w) : v = w := by
  apply Fin.ext
  exact hv.trans hw.symm

/-- The canonical traversal visits every bit position once, in increasing order. -/
def bitWalk (N : Nat) : List (BitNode N) := List.ofFn id

theorem bit_walk_length (N : Nat) : (bitWalk N).length = bitWidth N := by
  simp [bitWalk]

/-- A route labels each bit position with one bit from each output factor. -/
abbrev FactorRoute (N : Nat) := BitNode N → Bool × Bool

def encodeRoute (N p q : Nat) : FactorRoute N :=
  fun i => (p.testBit i.val, q.testBit i.val)

theorem canonical_factors_fit {N p q : Nat}
    (h : CanonicalFactors N (p, q)) :
    p < 2 ^ bitWidth N ∧ q < 2 ^ bitWidth N := by
  have hp : 1 ≤ p := by have := h.1.1; omega
  have hq : 1 ≤ q := by have := h.2.1.1; omega
  have hpN : p ≤ N := by
    have hm := Nat.mul_le_mul_left p hq
    simpa [h.2.2.2] using hm
  have hqN : q ≤ N := by
    have hm := Nat.mul_le_mul_right q hp
    simpa [h.2.2.2] using hm
  have hN : N < 2 ^ bitWidth N := Nat.lt_log2_self
  exact ⟨Nat.lt_of_le_of_lt hpN hN, Nat.lt_of_le_of_lt hqN hN⟩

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

/-- The route does retain all factor bits when they fit in the input width. -/
theorem encode_route_injective {N p q u v : Nat}
    (hp : p < 2 ^ bitWidth N) (hq : q < 2 ^ bitWidth N)
    (hu : u < 2 ^ bitWidth N) (hv : v < 2 ^ bitWidth N)
    (he : encodeRoute N p q = encodeRoute N u v) : p = u ∧ q = v := by
  constructor
  · apply bounded_bits_injective hp hu
    intro i
    exact congrArg Prod.fst (congrFun he i)
  · apply bounded_bits_injective hq hv
    intro i
    exact congrArg Prod.snd (congrFun he i)

/-- Global acceptance of a complete labeling. An efficient partial-prefix
viability test is not assumed. -/
def AcceptsRoute (N : Nat) (r : FactorRoute N) : Prop :=
  ∃ p q : Nat, CanonicalFactors N (p, q) ∧ r = encodeRoute N p q

/-- There exists exactly one globally accepted route for each semiprime.
This says nothing about how many failed routes a search must consider. -/
theorem accepted_route_exists_unique {N : Nat} (hN : IsSemiprime N) :
    ∃ r : FactorRoute N, AcceptsRoute N r ∧
      ∀ s : FactorRoute N, AcceptsRoute N s → s = r := by
  obtain ⟨⟨p, q⟩, hpq⟩ := canonical_factors_exist hN
  refine ⟨encodeRoute N p q, ⟨p, q, hpq, rfl⟩, ?_⟩
  intro s hs
  obtain ⟨u, v, huv, hs⟩ := hs
  have he := canonical_factors_unique huv hpq
  have hu : u = p := congrArg Prod.fst he
  have hv : v = q := congrArg Prod.snd he
  simpa [hu, hv] using hs

#print axioms canonical_factors_exist_unique
#print axioms encode_route_injective
#print axioms accepted_route_exists_unique

end BitRouteCore

/- END BitRouteCore -/


/- BEGIN BitRouteViability -/


/-!
# Exact continuation of a factor-bit route

Byline: Dom the Developer

Semantic theorems about prefixes of the unique globally accepted route.
They do not supply a fast viability test. Existential witnesses below are
not an implemented solver. Prefix is a semantic function; any implementation
must represent its significant finite part and charge the associated costs.
-/

namespace BitRouteViability
open BitRouteCore

abbrev BitPair := Bool × Bool
abbrev Prefix := Nat → BitPair

theorem accepted_routes_equal {N : Nat} {r s : FactorRoute N}
    (hr : AcceptsRoute N r) (hs : AcceptsRoute N s) : r = s := by
  obtain ⟨p, q, hpq, rfl⟩ := hr
  obtain ⟨u, v, huv, rfl⟩ := hs
  have he := canonical_factors_unique hpq huv
  have hp : p = u := congrArg Prod.fst he
  have hq : q = v := congrArg Prod.snd he
  cases hp
  cases hq
  rfl

/-- Only positions strictly below `k` are significant in `pref`. -/
def PrefixAgrees (N k : Nat) (pref : Prefix) (route : FactorRoute N) : Prop :=
  ∀ i : BitNode N, i.val < k → pref i.val = route i

/-- An actual globally accepted factor route extends this pref. -/
def Viable (N k : Nat) (pref : Prefix) : Prop :=
  ∃ route : FactorRoute N, AcceptsRoute N route ∧ PrefixAgrees N k pref route

def extend (pref : Prefix) (k : Nat) (b : BitPair) : Prefix :=
  fun i => if i = k then b else pref i

/-- With the factors already known, viability reduces to pref agreement. -/
theorem viability_iff_known_route {N k p q : Nat} (pref : Prefix)
    (hpq : CanonicalFactors N (p, q)) :
    Viable N k pref ↔ PrefixAgrees N k pref (encodeRoute N p q) := by
  constructor
  · rintro ⟨r, hr, ha⟩
    have he := accepted_routes_equal hr
      (show AcceptsRoute N (encodeRoute N p q) from ⟨p, q, hpq, rfl⟩)
    simpa [he] using ha
  · intro h
    exact ⟨encodeRoute N p q, ⟨p, q, hpq, rfl⟩, h⟩

theorem empty_prefix_viable {N : Nat} (hN : IsSemiprime N) (pref : Prefix) :
    Viable N 0 pref := by
  obtain ⟨r, hr, _⟩ := accepted_route_exists_unique hN
  exact ⟨r, hr, by intro i hi; omega⟩

theorem agrees_extend_iff {N k : Nat} (hk : k < bitWidth N)
    (pref : Prefix) (route : FactorRoute N) (b : BitPair) :
    PrefixAgrees N (k + 1) (extend pref k b) route ↔
      PrefixAgrees N k pref route ∧ b = route ⟨k, hk⟩ := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i (by omega)
      simpa [extend, Nat.ne_of_lt hi] using hh
    · simpa [extend] using h ⟨k, hk⟩ (Nat.lt_succ_self k)
  · rintro ⟨ha, hb⟩ i hi
    by_cases he : i.val = k
    · have hi' : i = ⟨k, hk⟩ := Fin.ext he
      subst i
      simpa [extend] using hb
    · have hh := ha i (by omega)
      simpa [extend, he] using hh

/-- Exactly one next symbol is globally viable. This uses full acceptance. -/
theorem unique_viable_next {N k : Nat} (hk : k < bitWidth N)
    (pref : Prefix) (hv : Viable N k pref) :
    ∃ b : BitPair, Viable N (k + 1) (extend pref k b) ∧
      ∀ c : BitPair, Viable N (k + 1) (extend pref k c) → c = b := by
  obtain ⟨r, hr, ha⟩ := hv
  refine ⟨r ⟨k, hk⟩, ?_, ?_⟩
  · exact ⟨r, hr, (agrees_extend_iff hk pref r _).2 ⟨ha, rfl⟩⟩
  · rintro c ⟨s, hs, has⟩
    have he := accepted_routes_equal hs hr
    have hc := ((agrees_extend_iff hk pref s c).1 has).2
    simpa [he] using hc

/-- A viable full-width pref is itself the accepted factor route. -/
theorem full_width_viable_iff (N : Nat) (pref : Prefix) :
    Viable N (bitWidth N) pref ↔
      AcceptsRoute N (fun i => pref i.val) := by
  constructor
  · rintro ⟨r, hr, ha⟩
    have he : (fun i : BitNode N => pref i.val) = r := by
      funext i
      exact ha i i.isLt
    simpa [he] using hr
  · intro h
    exact ⟨(fun i => pref i.val), h, by intro i hi; rfl⟩

/-- A correctness contract for a next-bit rule. It includes NO cost claim. -/
def SelectorCorrect (choose : Nat → Nat → Prefix → BitPair) : Prop :=
  ∀ N k pref, k < bitWidth N → Viable N k pref →
    Viable N (k + 1) (extend pref k (choose N k pref))

def chosenPrefix (choose : Nat → Nat → Prefix → BitPair) (N : Nat) : Nat → Prefix
  | 0 => fun _ => (false, false)
  | k + 1 =>
      let pref := chosenPrefix choose N k
      extend pref k (choose N k pref)

theorem chosen_prefix_viable {choose : Nat → Nat → Prefix → BitPair}
    (hchoose : SelectorCorrect choose) {N : Nat} (hN : IsSemiprime N) :
    ∀ k, k ≤ bitWidth N → Viable N k (chosenPrefix choose N k) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact empty_prefix_viable hN _
  | succ k ih =>
      intro hk
      exact hchoose N k _ (by omega) (ih (by omega))

/-- Conditional recovery after exactly `bitWidth N` selector calls.
This does not supply a selector or bound the work of one call. -/
theorem correct_selector_recovers {choose : Nat → Nat → Prefix → BitPair}
    (hchoose : SelectorCorrect choose) {N : Nat} (hN : IsSemiprime N) :
    AcceptsRoute N (fun i => chosenPrefix choose N (bitWidth N) i.val) := by
  exact (full_width_viable_iff N _).1
    (chosen_prefix_viable hchoose hN (bitWidth N) (Nat.le_refl _))

#print axioms unique_viable_next
#print axioms full_width_viable_iff
#print axioms correct_selector_recovers

end BitRouteViability

/- END BitRouteViability -/


/- BEGIN LowBitBranching -/


/-!
# Exact branching in low-bit multiplication constraints

Byline: Dom the Developer

These results concern a specific local residue graph. They do not assert a
lower bound for factoring or rule out a globally informed selector.
-/

namespace LowBitBranching

def bit (b : Bool) : Int := if b then 1 else 0

def ParityCompatible (t : Int) (alpha beta : Bool) : Prop :=
  (t + bit alpha + bit beta) % 2 = 0

def child (t : Int) (alpha : Bool) : Bool × Bool :=
  (alpha, if t % 2 = 0 then alpha else !alpha)

theorem parity_compatible_iff (t : Int) (alpha beta : Bool) :
    ParityCompatible t alpha beta ↔
      (t % 2 = 0 ∧ alpha = beta) ∨ (t % 2 = 1 ∧ alpha ≠ beta) := by
  cases alpha <;> cases beta <;> simp [ParityCompatible, bit] <;> omega

/-- The complete next-bit possibilities are two distinct Boolean pairs. -/
theorem parity_exactly_two (t : Int) :
    child t false ≠ child t true ∧
      ∀ z : Bool × Bool,
        ParityCompatible t z.1 z.2 ↔ z = child t false ∨ z = child t true := by
  constructor
  · intro he
    have hf := congrArg Prod.fst he
    simp [child] at hf
  · intro ⟨alpha, beta⟩
    cases alpha <;> cases beta <;> by_cases ht : t % 2 = 0 <;>
      simp [ParityCompatible, bit, child, ht] <;> omega

/-- Algebraic identity used when adjoining one bit to both factor prefixes. -/
theorem lift_identity (N m a b t x y : Int) (h : a * b - N = m * t) :
    (a + x * m) * (b + y * m) - N =
      m * (t + x * b + y * a + x * y * m) := by
  grind

/-- For odd prefixes and an even positive modulus, lifting compatibility
depends on exactly one parity equation. The quotient t may be negative. -/
theorem lift_compatible_iff (N m a b t : Int)
    (hm : 0 < m) (heven : m % 2 = 0)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : a * b - N = m * t) (alpha beta : Bool) :
    ((a + bit alpha * m) * (b + bit beta * m) - N) % (2 * m) = 0 ↔
      ParityCompatible t alpha beta := by
  rw [lift_identity N m a b t (bit alpha) (bit beta) h,
    Int.mul_comm 2 m, Int.mul_emod_mul_of_pos _ _ hm]
  have hpar :
      (t + bit alpha * b + bit beta * a + bit alpha * bit beta * m) % 2 =
      (t + bit alpha + bit beta) % 2 := by
    simp [Int.add_emod, Int.mul_emod, ha, hb, heven]
  rw [hpar]
  unfold ParityCompatible
  constructor
  · intro hz
    have : m ≠ 0 := by omega
    grind
  · intro hz
    rw [hz]
    simp

/-- Exact general two-child theorem for a compatible pair of odd prefixes. -/
theorem compatible_lifts_exactly_two (N m a b t : Int)
    (hm : 0 < m) (heven : m % 2 = 0)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : a * b - N = m * t) :
    child t false ≠ child t true ∧
      ∀ z : Bool × Bool,
        ((a + bit z.1 * m) * (b + bit z.2 * m) - N) % (2 * m) = 0 ↔
          z = child t false ∨ z = child t true := by
  refine ⟨(parity_exactly_two t).1, ?_⟩
  intro z
  exact (lift_compatible_iff N m a b t hm heven ha hb h z.1 z.2).trans
    ((parity_exactly_two t).2 z)

/-- The graph's binary-modulus specialization. -/
theorem binary_lifts_exactly_two (N a b t : Int) (k : Nat) (hk : 1 ≤ k)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : a * b - N = (2 : Int) ^ k * t) :
    child t false ≠ child t true ∧
      ∀ z : Bool × Bool,
        ((a + bit z.1 * 2 ^ k) * (b + bit z.2 * 2 ^ k) - N) %
          (2 * 2 ^ k) = 0 ↔ z = child t false ∨ z = child t true := by
  have hm : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have heven : (2 : Int) ^ k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ j => simp [Int.pow_succ]
  exact compatible_lifts_exactly_two N (2 ^ k) a b t hm heven ha hb h

/-- The same two-child statement starts directly from product congruence,
without requiring the caller to supply the quotient t. -/
theorem binary_compatible_pair_has_two_children
    (N a b : Int) (k : Nat) (hk : 1 ≤ k)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hcompat : (a * b - N) % (2 ^ k) = 0) :
    ∃ z0 z1 : Bool × Bool, z0 ≠ z1 ∧
      ∀ z : Bool × Bool,
        ((a + bit z.1 * 2 ^ k) * (b + bit z.2 * 2 ^ k) - N) %
          (2 * 2 ^ k) = 0 ↔ z = z0 ∨ z = z1 := by
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hcompat
  exact ⟨child t false, child t true,
    binary_lifts_exactly_two N a b t k hk ha hb ht⟩

/-- A finite divisor check proves the ordinary unbounded definition of prime. -/
theorem prime_of_bounded_divisors (p : Nat) (hp : 1 < p)
    (htest : ∀ d : Fin (p + 1), d.val ∣ p → d.val = 1 ∨ d.val = p) :
    BitRouteCore.IsPrime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hdp : d ≤ p := Nat.le_of_dvd (by omega) hd
  exact htest ⟨d, by omega⟩ hd

theorem prime_five : BitRouteCore.IsPrime 5 :=
  prime_of_bounded_divisors 5 (by decide) (by decide)

theorem prime_seven : BitRouteCore.IsPrime 7 :=
  prime_of_bounded_divisors 7 (by decide) (by decide)

theorem prime_eleven : BitRouteCore.IsPrime 11 :=
  prime_of_bounded_divisors 11 (by decide) (by decide)

theorem prime_thirteen : BitRouteCore.IsPrime 13 :=
  prime_of_bounded_divisors 13 (by decide) (by decide)

theorem canonical_65 : BitRouteCore.CanonicalFactors 65 (5, 13) :=
  ⟨prime_five, prime_thirteen, by decide, by decide⟩

theorem canonical_77 : BitRouteCore.CanonicalFactors 77 (7, 11) :=
  ⟨prime_seven, prime_eleven, by decide, by decide⟩

/-- A purported selector may see the suffix length, the full input width,
and the suffix. It does not see the remaining bits of N. -/
def SuffixSelectorCorrect (select : Nat → Nat → Nat → Nat × Nat) : Prop :=
  ∀ N p q k : Nat, BitRouteCore.CanonicalFactors N (p, q) →
    0 < k → k ≤ BitRouteCore.bitWidth N →
      select k (BitRouteCore.bitWidth N) (N % 2 ^ k) = (p % 2 ^ k, q % 2 ^ k)

/-- Both inputs have width seven and suffix 01, but their true factor
suffixes differ. This rules out suffix-only recovery, not full-input recovery. -/
theorem no_suffix_only_selector (select : Nat → Nat → Nat → Nat × Nat) :
    ¬ SuffixSelectorCorrect select := by
  intro h
  have h65 := h 65 5 13 2 canonical_65 (by decide) (by decide)
  have h77 := h 77 7 11 2 canonical_77 (by decide) (by decide)
  change select 2 7 1 = (1, 1) at h65
  change select 2 7 1 = (3, 3) at h77
  have hbad := congrArg Prod.fst (h65.symm.trans h77)
  contradiction

#print axioms lift_identity
#print axioms binary_lifts_exactly_two
#print axioms binary_compatible_pair_has_two_children
#print axioms no_suffix_only_selector

end LowBitBranching

/- END LowBitBranching -/


/- BEGIN BitMachine -/


/-!
# A bit-step operational conjecture for semiprime routes

Byline: Dom the Developer

This file states an open conjecture using an explicit deterministic tape-machine
model. A single fixed finite transition table reads one finite input symbol and
one finite work symbol. One transition can write one work cell, move each head
at most one cell, and emit at most one pair of bits. The input tape initially
contains only the binary digits of N and boundary markers; the work tape starts
blank. There are no arithmetic instructions or arbitrary-natural-number oracle
calls in the transition table.

The functions representing tapes are mathematical descriptions of cell contents.
Reading the currently scanned cell is the ordinary tape-machine primitive; the
Lean implementation of `inputAt` is not a claim of a constant-time arithmetic
procedure for extracting an arbitrary distant bit. Reaching a distant cell
requires the counted single-cell head moves below.

`FastUnambiguousBitGraphConjecture` is a proposition definition, not a theorem.
-/

namespace BitMachine

open BitRouteCore

inductive Direction where
  | left
  | stay
  | right
deriving DecidableEq, Repr

inductive InputSymbol where
  | start
  | bit (value : Bool)
  | finish
  | blank
deriving DecidableEq, Repr

/-- Both tapes are one-sided; moving left from cell zero stays at zero. -/
def move (d : Direction) (position : Nat) : Nat :=
  match d with
  | .left => position - 1
  | .stay => position
  | .right => position + 1

theorem move_at_most_one (d : Direction) (position : Nat) :
    move d position ≤ position + 1 ∧ position ≤ move d position + 1 := by
  cases d <;> simp [move] <;> omega

/-- N's binary input, in least-significant-bit-first order with markers. -/
def inputAt (N position : Nat) : InputSymbol :=
  if position = 0 then .start
  else if position ≤ bitWidth N then .bit (N.testBit (position - 1))
  else if position = bitWidth N + 1 then .finish
  else .blank

structure Instruction (states alphabet : Nat) where
  next : Fin states
  write : Fin alphabet
  inputMove : Direction
  workMove : Direction
  emit : Option (Bool × Bool)

/-- `none` means halt. Every other action has a fixed finite description. -/
structure Machine (states alphabet : Nat) where
  initial : Fin states
  blank : Fin alphabet
  transition : Fin states → InputSymbol → Fin alphabet →
    Option (Instruction states alphabet)

structure Configuration (states alphabet : Nat) where
  control : Fin states
  inputHead : Nat
  workHead : Nat
  workTape : Nat → Fin alphabet
  outputRev : List (Bool × Bool)
  halted : Bool

def initialConfiguration {states alphabet : Nat}
    (M : Machine states alphabet) : Configuration states alphabet where
  control := M.initial
  inputHead := 0
  workHead := 0
  workTape := fun _ => M.blank
  outputRev := []
  halted := false

/-- One counted transition. Output is stored reversed so emission is one cons. -/
def step {states alphabet : Nat} (M : Machine states alphabet) (N : Nat)
    (c : Configuration states alphabet) : Configuration states alphabet :=
  if c.halted then c
  else
    match M.transition c.control (inputAt N c.inputHead) (c.workTape c.workHead) with
    | none => { c with halted := true }
    | some instruction => {
        control := instruction.next
        inputHead := move instruction.inputMove c.inputHead
        workHead := move instruction.workMove c.workHead
        workTape := fun position =>
          if position = c.workHead then instruction.write else c.workTape position
        outputRev := match instruction.emit with
          | none => c.outputRev
          | some bits => bits :: c.outputRev
        halted := false
      }

def run {states alphabet : Nat} (M : Machine states alphabet) (N : Nat) :
    Nat → Configuration states alphabet
  | 0 => initialConfiguration M
  | steps + 1 => step M N (run M N steps)

/-- Relational notation for the deterministic transition graph. -/
def Successor {states alphabet : Nat} (M : Machine states alphabet) (N : Nat)
    (before after : Configuration states alphabet) : Prop :=
  after = step M N before

theorem successor_unique {states alphabet N : Nat} (M : Machine states alphabet)
    {before after₁ after₂ : Configuration states alphabet}
    (h₁ : Successor M N before after₁) (h₂ : Successor M N before after₂) :
    after₁ = after₂ := h₁.trans h₂.symm

/-- A complete computation trace starts at the fixed blank-work configuration. -/
def IsTrace {states alphabet : Nat} (M : Machine states alphabet) (N : Nat)
    (trace : Nat → Configuration states alphabet) : Prop :=
  trace 0 = initialConfiguration M ∧
    ∀ t : Nat, Successor M N (trace t) (trace (t + 1))

theorem run_is_trace {states alphabet : Nat} (M : Machine states alphabet) (N : Nat) :
    IsTrace M N (run M N) := by
  exact ⟨rfl, fun _ => rfl⟩

theorem trace_equals_run {states alphabet N : Nat} (M : Machine states alphabet)
    {trace : Nat → Configuration states alphabet} (h : IsTrace M N trace) :
    trace = run M N := by
  funext t
  induction t with
  | zero => exact h.1
  | succ t ih =>
    calc
      trace (t + 1) = step M N (trace t) := h.2 t
      _ = step M N (run M N t) := by rw [ih]
      _ = run M N (t + 1) := rfl

theorem trace_unique {states alphabet N : Nat} (M : Machine states alphabet)
    {trace₁ trace₂ : Nat → Configuration states alphabet}
    (h₁ : IsTrace M N trace₁) (h₂ : IsTrace M N trace₂) : trace₁ = trace₂ := by
  exact (trace_equals_run M h₁).trans (trace_equals_run M h₂).symm

theorem halted_step_stable {states alphabet N : Nat} (M : Machine states alphabet)
    (c : Configuration states alphabet) (h : c.halted = true) : step M N c = c := by
  simp [step, h]

theorem step_output_length_le {states alphabet N : Nat} (M : Machine states alphabet)
    (c : Configuration states alphabet) :
    (step M N c).outputRev.length ≤ c.outputRev.length + 1 := by
  unfold step
  split
  · omega
  · split
    · simp
    · split <;> simp

theorem run_output_length_le {states alphabet : Nat} (M : Machine states alphabet)
    (N steps : Nat) : (run M N steps).outputRev.length ≤ steps := by
  induction steps with
  | zero => simp [run, initialConfiguration]
  | succ steps ih =>
    have hs := step_output_length_le M (N := N) (run M N steps)
    change (step M N (run M N steps)).outputRev.length ≤ steps + 1
    omega

theorem step_heads_le {states alphabet N : Nat} (M : Machine states alphabet)
    (c : Configuration states alphabet) :
    (step M N c).inputHead ≤ c.inputHead + 1 ∧
      (step M N c).workHead ≤ c.workHead + 1 := by
  unfold step
  split
  · omega
  · split
    · simp
    · exact ⟨(move_at_most_one _ _).1, (move_at_most_one _ _).1⟩

/-- No distant input or work cell can be accessed by teleporting the head. -/
theorem run_heads_le {states alphabet : Nat} (M : Machine states alphabet)
    (N steps : Nat) :
    (run M N steps).inputHead ≤ steps ∧ (run M N steps).workHead ≤ steps := by
  induction steps with
  | zero => simp [run, initialConfiguration]
  | succ steps ih =>
    have hs := step_heads_le M (N := N) (run M N steps)
    change (step M N (run M N steps)).inputHead ≤ steps + 1 ∧
      (step M N (run M N steps)).workHead ≤ steps + 1
    omega

/-- Chronological output equals the bit labels of an accepted factor route. -/
def OutputAccepted {states alphabet : Nat} (N : Nat)
    (c : Configuration states alphabet) : Prop :=
  ∃ route : FactorRoute N,
    AcceptsRoute N route ∧ c.outputRev.reverse = List.ofFn route

theorem accepted_output_length {states alphabet N : Nat}
    (c : Configuration states alphabet) (h : OutputAccepted N c) :
    c.outputRev.length = bitWidth N := by
  obtain ⟨route, _, he⟩ := h
  have hl := congrArg List.length he
  simpa using hl

/-- Merely writing the required answer requires at least one step per input bit. -/
theorem accepted_run_needs_width_steps {states alphabet N steps : Nat}
    (M : Machine states alphabet) (h : OutputAccepted N (run M N steps)) :
    bitWidth N ≤ steps := by
  have hl := run_output_length_le M N steps
  rw [accepted_output_length _ h] at hl
  exact hl

/--
OPEN CONJECTURE. A single deterministic finite-control, finite-alphabet machine
produces the unique accepted factor route on every semiprime input and halts
within a polynomial number of the bit-level transitions defined above.

The existential machine, constants C and d are chosen ONCE, before N. There is
no per-input advice, factor oracle, free precomputation, or declared cost field.
The cost is the actual number of applications of `step` from the fixed initial
configuration. This formulation concerns a uniform classical deterministic
algorithm; it makes no quantum-computation claim.
-/
def FastUnambiguousBitGraphConjecture : Prop :=
  ∃ states alphabet : Nat, ∃ M : Machine states alphabet, ∃ C d : Nat,
    0 < C ∧ ∀ N : Nat, IsSemiprime N →
      ∃ steps : Nat,
        steps ≤ C * (bitWidth N) ^ d ∧
        (run M N steps).halted = true ∧
        OutputAccepted N (run M N steps)

#print axioms successor_unique
#print axioms trace_unique
#print axioms accepted_run_needs_width_steps

end BitMachine

/- END BitMachine -/
