import Std
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Tauto
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.GCDMonoid.Finset

/-! ## Cyclic -/
/-!
# Exact splitting in cyclic exponent coordinates

For cyclic groups of orders 2u and 4u, represent the initial points by
generator exponents i and j. A component is the identity after powering by
m precisely when its group order divides m times its generator exponent.
The public exponent is 2uv, with u and v odd, so the dyadic checks occur
at uv and 2uv. The lemmas below actually only need u positive and v odd.
All counts enumerate genuine generator indices with List.range.
-/
namespace Antiprime.Cyclic

def asymmetric (left right : Prop) : Prop :=
  (left ∧ ¬right) ∨ (¬left ∧ right)

def ladderWins (u v i j : Nat) : Prop :=
  asymmetric (2*u ∣ (u*v)*i) (4*u ∣ (u*v)*j) ∨
  asymmetric (2*u ∣ (2*u*v)*i) (4*u ∣ (2*u*v)*j)

instance (u v i j : Nat) : Decidable (ladderWins u v i j) := by
  unfold ladderWins asymmetric
  infer_instance

private theorem oddMulTwo (v n : Nat) (hv : v % 2 = 1) :
    (2 ∣ v*n) ↔ n%2 = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hv, Nat.one_mul, Nat.mod_mod]

private theorem oddMulFour (v n : Nat) (hv : v % 2 = 1) :
    (4 ∣ v*n) ↔ n%4 = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  have choices : v%4 = 1 ∨ v%4 = 3 := by omega
  rcases choices with h | h <;> rw [h] <;> omega

/-- Classification of every actual pair of generator exponents. -/
theorem wins_iff (u v i j : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    ladderWins u v i j ↔ j%4 ≠ 2*(i%2) := by
  have preLeft : (2*u ∣ (u*v)*i) ↔ i%2 = 0 := by
    rw [Nat.mul_comm 2 u, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hu, oddMulTwo v i hv]
  have preRight : (4*u ∣ (u*v)*j) ↔ j%4 = 0 := by
    rw [Nat.mul_comm 4 u, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left hu, oddMulFour v j hv]
  have postLeft : 2*u ∣ (2*u*v)*i := by
    exact ⟨v*i, Nat.mul_assoc _ _ _⟩
  have postRight : (4*u ∣ (2*u*v)*j) ↔ j%2 = 0 := by
    have h2u : 0 < 2*u := by omega
    have h4 : 4*u = (2*u)*2 := by omega
    rw [h4, Nat.mul_assoc (2*u) v j, Nat.mul_dvd_mul_iff_left h2u, oddMulTwo v j hv]
  unfold ladderWins asymmetric
  rw [preLeft, preRight, postRight]
  simp only [postLeft, true_and, not_true_eq_false, false_and, or_false]
  omega

private theorem residue_block (b i : Nat) :
    [4*b,4*b+1,4*b+2,4*b+3].countP (fun j => decide (j%4 ≠ 2*(i%2))) = 3 := by
  have hi : i%2 = 0 ∨ i%2 = 1 := by omega
  have h0 : 4*b%4=0 := by omega
  have h1 : (4*b+1)%4=1 := by omega
  have h2 : (4*b+2)%4=2 := by omega
  have h3 : (4*b+3)%4=3 := by omega
  rcases hi with hi|hi <;> simp [hi, h0, h1, h2, h3]

private theorem residue_count (blocks i : Nat) :
    (List.range (4*blocks)).countP (fun j => decide (j%4 ≠ 2*(i%2))) = 3*blocks := by
  induction blocks with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih]
    have hb : (List.range 4).map (fun x => 4*b+x) = [4*b,4*b+1,4*b+2,4*b+3] := by
      simp [List.range_succ]
    rw [hb, residue_block b i]
    omega

/-- For *each fixed left point*, exactly 3u of all 4u right points split. -/
theorem winning_right_points (u v i : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    (List.range (4*u)).countP (fun j => decide (ladderWins u v i j)) = 3*u := by
  simp only [wins_iff u v i _ hu hv]
  exact residue_count u i

/-- Cardinality summed over both independent, uniformly indexed cyclic groups. -/
def wins (u v : Nat) : Nat :=
  ((List.range (2*u)).map fun i =>
    (List.range (4*u)).countP fun j => decide (ladderWins u v i j)).sum

private theorem sumConstant (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul]
    simp

theorem total_wins (u v : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    wins u v = (2*u)*(3*u) := by
  unfold wins
  simp only [winning_right_points u v _ hu hv]
  exact sumConstant (2*u) (3*u)

/-- Exact probability written as an equality of integer counts. -/
theorem three_quarters (u v : Nat) (hu : 0 < u) (hv : v%2 = 1) :
    4 * wins u v = 3 * ((2*u)*(4*u)) := by
  rw [total_wins u v hu hv]
  ac_rfl

end Antiprime.Cyclic

/-! ## Family -/
/-!
# The D = 2 aligned prime family

The two local cyclic orders, the dyadic exponents, and the six successful
low-index pairs are computed explicitly. The uniform distribution used here is
uniform on the product of the two local norm-one groups after choosing generators.
-/

namespace Antiprimes.Family

def p (k : ℕ) := 8*k+7
def q (k : ℕ) := 16*k+11
def oddPart (k : ℕ) := 4*k+3
def multiplier (k : ℕ) := 16*k+13

theorem partner (k : ℕ) : q k = 2*p k-3 := by unfold p q; omega

theorem signs (k : ℕ) [Fact (p k).Prime] [Fact (q k).Prime] :
    legendreSym (p k) 2 = 1 ∧ legendreSym (q k) 2 = -1 := by
  constructor
  · rw [legendreSym.at_two (by unfold p; omega), ZMod.χ₈_nat_eq_if_mod_eight]
    unfold p
    simp [Nat.add_mod, Nat.mul_mod]
  · rw [legendreSym.at_two (by unfold q; omega), ZMod.χ₈_nat_eq_if_mod_eight]
    unfold q
    simp [Nat.add_mod, Nat.mul_mod]

theorem public_jacobi (k : ℕ) : jacobiSym 2 (p k*q k) = -1 := by
  have h : (p k*q k) % 8 = 5 := by
    rw [Nat.mul_mod]; unfold p q; simp [Nat.add_mod,Nat.mul_mod]
  have hOdd : (p k*q k) % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hOdd),ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hOdd,h]

theorem local_orders (k : ℕ) :
    p k - 1 = oddPart k*2 ∧ q k + 1 = oddPart k*4 ∧
    Nat.gcd (p k-1) (q k+1) = oddPart k*2 ∧
    (oddPart k*2) % 4 = 2 := by
  have hp : p k - 1 = oddPart k*2 := by unfold p oddPart; omega
  have hq : q k + 1 = oddPart k*4 := by unfold q oddPart; omega
  refine ⟨hp,hq,?_,?_⟩
  · rw [hp,hq,Nat.gcd_mul_left]; rfl
  · unfold oddPart; omega

theorem public_exponent (k : ℕ) :
    p k*q k+1 = 2*(oddPart k*multiplier k) ∧
    (oddPart k*multiplier k)%2 = 1 := by
  constructor
  · unfold p q oddPart multiplier; ring
  · rw [Nat.mul_mod]; unfold oddPart multiplier; simp [Nat.add_mod,Nat.mul_mod]

/-- A single split test in cyclic-generator coordinates.
A power equals the identity in one local group exactly when its order divides
the group-coordinate exponent. -/
def splitStep (left right exponent x y : ℕ) : Bool :=
  decide (left ∣ exponent*x) != decide (right ∣ exponent*y)

/-- The odd exponent followed by its double, the public exponent. -/
def chain (k x y : ℕ) : Bool :=
  let m := oddPart k
  let u := m*multiplier k
  splitStep (m*2) (m*4) u x y || splitStep (m*2) (m*4) (2*u) x y

def lowWins (r s : ℕ) : Bool :=
  (decide (2 ∣ r) != decide (4 ∣ s)) || !(decide (2 ∣ s))

theorem chain_iff_low (k x y : ℕ) : chain k x y = lowWins x y := by
  let m := oddPart k
  let c := multiplier k
  have hm : 0 < m := by dsimp [m,oddPart]; omega
  have hc : c % 4 = 1 := by dsimp [c,multiplier]; omega
  have h₂ : Nat.Coprime 2 c := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have h₄ : Nat.Coprime 4 c := by
    change Nat.gcd 4 c = 1
    rw [Nat.gcd_rec, hc]; decide
  have first2 : ∀ z, (m*2 ∣ (m*c)*z) ↔ 2 ∣ z := by
    intro z
    rw [Nat.mul_assoc,Nat.mul_dvd_mul_iff_left hm,h₂.dvd_mul_left]
  have first4 : ∀ z, (m*4 ∣ (m*c)*z) ↔ 4 ∣ z := by
    intro z
    rw [Nat.mul_assoc,Nat.mul_dvd_mul_iff_left hm,h₄.dvd_mul_left]
  have second2 : m*2 ∣ (2*(m*c))*x := ⟨c*x, by ring⟩
  have second4 : (m*4 ∣ (2*(m*c))*y) ↔ 2 ∣ y := by
    rw [show 2*(m*c)*y = m*(c*(2*y)) by ring, Nat.mul_dvd_mul_iff_left hm,
      h₄.dvd_mul_left]
    exact Nat.mul_dvd_mul_iff_left (a:=2) (b:=2) (c:=y) (by decide)
  change (splitStep (m*2) (m*4) (m*c) x y || splitStep (m*2) (m*4) (2*(m*c)) x y) = _
  simp [splitStep,first2,first4,second2,second4,lowWins]

theorem blocks (k i j : ℕ) (r : Fin 2) (s : Fin 4) :
    chain k (2*i+r.val) (4*j+s.val) = lowWins r.val s.val := by
  rw [chain_iff_low]
  have hx : 2 ∣ 2*i+r.val ↔ 2 ∣ r.val := by omega
  have hy4 : 4 ∣ 4*j+s.val ↔ 4 ∣ s.val := by omega
  have hy2 : 2 ∣ 4*j+s.val ↔ 2 ∣ s.val := by omega
  simp [lowWins,hx,hy4,hy2]

theorem low_win_count :
    ((Finset.univ : Finset (Fin 2 × Fin 4)).filter
      (fun t => lowWins t.1.val t.2.val)).card = 6 := by decide

private def blockEquiv (m : ℕ) :
    ((Fin m × Fin m) × (Fin 2 × Fin 4)) ≃ (Fin (m*2) × Fin (m*4)) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (finProdFinEquiv.prodCongr finProdFinEquiv)

/-- Count the actual cyclic-generator indices over the full local groups. -/
theorem full_win_count (k : ℕ) :
    ((Finset.univ : Finset (Fin (oddPart k*2) × Fin (oddPart k*4))).filter
      (fun t => chain k t.1.val t.2.val)).card = 6 * (oddPart k)^2 := by
  let m := oddPart k
  let f : (Fin (m*2) × Fin (m*4)) → ℕ := fun t => if chain k t.1.val t.2.val then 1 else 0
  rw [Finset.card_filter]
  change ∑ t, f t = 6*m^2
  rw [← (blockEquiv m).sum_comp f, Fintype.sum_prod_type]
  have h (ij : Fin m × Fin m) (rs : Fin 2 × Fin 4) :
      f (blockEquiv m (ij,rs)) = if lowWins rs.1.val rs.2.val then 1 else 0 := by
    change (if chain k (rs.1.val + 2*ij.1.val) (rs.2.val + 4*ij.2.val) then 1 else 0) = _
    rw [Nat.add_comm rs.1.val, Nat.add_comm rs.2.val, blocks]
  simp_rw [h]
  have hsmall : (∑ t : Fin 2 × Fin 4, if lowWins t.1.val t.2.val then 1 else 0) = 6 := by decide
  rw [hsmall]
  simp
  ring

/-- Exact probability under uniform independent local cyclic indices. -/
theorem three_quarters (k : ℕ) :
    (((Finset.univ : Finset (Fin (oddPart k*2) × Fin (oddPart k*4))).filter
      (fun t => chain k t.1.val t.2.val)).card : ℚ) /
        Fintype.card (Fin (oddPart k*2) × Fin (oddPart k*4)) = 3/4 := by
  rw [full_win_count]
  have hm : oddPart k ≠ 0 := by unfold oddPart; omega
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  ring

/-- Divisibility in the certified count is precisely the identity test on
powers of local generators, for arbitrary groups with those generator orders. -/
theorem cyclic_identity_test {G H : Type*} [Group G] [Group H]
    [DecidableEq G] [DecidableEq H] (g : G) (h : H) (k x y n : ℕ)
    (hg : orderOf g = oddPart k*2) (hh : orderOf h = oddPart k*4) :
    (decide ((g^x)^n = 1) != decide ((h^y)^n = 1)) =
      splitStep (oddPart k*2) (oddPart k*4) n x y := by
  simp only [splitStep, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg,hh]
  rw [Nat.mul_comm x n, Nat.mul_comm y n]

/-- Every failure of the two-step chain has already reached the identity
in *both* local groups. Further positive powers preserve that failure. -/
theorem persistent_failure (k x y : ℕ) (miss : chain k x y = false) (factor : ℕ) :
    let m := oddPart k
    let E := 2*(m*multiplier k)
    m*2 ∣ E*factor*x ∧ m*4 ∣ E*factor*y := by
  have hyEven : 2 ∣ y := by
    rw [chain_iff_low] at miss
    by_contra hy
    simp [lowWins,hy] at miss
  obtain ⟨b,rfl⟩ := hyEven
  dsimp
  constructor
  · exact ⟨multiplier k*factor*x, by ring⟩
  · exact ⟨multiplier k*factor*b, by ring⟩

end Antiprimes.Family

/-! ## Dyadic -/
/-!
# Counting simultaneous dyadic deaths

For two independent uniform elements of cyclic groups of order `2^e`, the
elements reach the identity at the same squaring step exactly when their
orders agree. We count actual pairs of group elements, without division or
rounding. After a separating residual prime-power stage, failure requires
both residual points to have been identities and the dyadic orders to agree.
The count inequalities below apply to this residual-success regime.
-/

namespace Antiprime.Dyadic

open Finset

variable (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]

/-- Pairs whose two orders coincide. -/
noncomputable def ties : Finset (G × H) := by
  classical exact univ.filter (fun xy : G × H => orderOf xy.1 = orderOf xy.2)

/-- Two elements in these dyadic components have identical identity records through
all squaring steps precisely when their orders coincide. -/
theorem tie_iff_same_squaring_record (e : ℕ) (hg : Fintype.card G = 2^e)
    (hh : Fintype.card H = 2^e) (x : G) (y : H) :
    orderOf x = orderOf y ↔
      ∀ j ≤ e, (x^(2^j) = 1 ↔ y^(2^j) = 1) := by
  constructor
  · intro heq j _
    simp only [← orderOf_dvd_iff_pow_eq_one, heq]
  · intro h
    have hx := orderOf_dvd_card (x := x)
    have hy := orderOf_dvd_card (x := y)
    rw [hg] at hx
    rw [hh] at hy
    obtain ⟨i, hi, hxi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    obtain ⟨j, hj, hyj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
    apply Nat.dvd_antisymm
    · rw [hyj]
      apply orderOf_dvd_of_pow_eq_one
      exact (h j hj).mpr (hyj ▸ pow_orderOf_eq_one y)
    · rw [hxi]
      apply orderOf_dvd_of_pow_eq_one
      exact (h i hi).mp (hxi ▸ pow_orderOf_eq_one x)

/-- The distinguished residual label encodes both residual identities. In the
covered regime all other labels separate at some point of the probe.
The remaining failures are actual pairs having coincident dyadic orders. -/
noncomputable def misses (m : ℕ) : Finset ((G × H) × Fin (m+1)) := by
  classical exact univ.filter (fun z => z.2 = 0 ∧ orderOf z.1.1 = orderOf z.1.2)

theorem card_misses (m : ℕ) : (misses G H m).card = (ties G H).card := by
  classical
  have h : misses G H m = (ties G H) ×ˢ ({0} : Finset (Fin (m+1))) := by
    ext x
    simp only [misses, ties, mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_comm]
  rw [h, card_product]
  simp

omit [Group G] [Group H] in
theorem normalized_space_card (m e : ℕ) (hg : Fintype.card G = 2^e)
    (hh : Fintype.card H = 2^e) :
    Fintype.card ((G × H) × Fin (m+1)) = (m+1)*4^e := by
  simp only [Fintype.card_prod, Fintype.card_fin, hg, hh]
  have hpow : (2^e : ℕ)^2 = 4^e := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [← pow_two, hpow, Nat.mul_comm]

variable [IsCyclic G] [IsCyclic H]

/-- Actual pair counts, partitioned by the possible dyadic orders. -/
theorem ties_eq_sum (e : ℕ) (hg : Fintype.card G = 2^e)
    (hh : Fintype.card H = 2^e) :
    (ties G H).card = ∑ j ∈ range (e+1), (Nat.totient (2^j))^2 := by
  classical
  let t := (range (e+1)).image (fun j : ℕ => 2^j)
  have hmap : (↑(ties G H) : Set (G × H)).MapsTo
      (fun xy => orderOf xy.1) (↑t : Set ℕ) := by
    intro xy _
    have hd := orderOf_dvd_card (x := xy.1)
    rw [hg] at hd
    obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), heq.symm⟩
  rw [card_eq_sum_card_fiberwise hmap]
  unfold t
  rw [sum_image]
  · apply sum_congr rfl
    intro j hj
    have hje : j ≤ e := by simpa using mem_range.mp hj
    have hd : 2^j ∣ 2^e := pow_dvd_pow 2 hje
    have heq :
        ((ties G H).filter (fun xy => orderOf xy.1 = 2^j)) =
          (univ.filter (fun x : G => orderOf x = 2^j)) ×ˢ
            (univ.filter (fun y : H => orderOf y = 2^j)) := by
      ext xy
      simp only [ties, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨hxy,hx⟩; exact ⟨hx,hxy ▸ hx⟩
      · rintro ⟨hx,hy⟩; exact ⟨hx.trans hy.symm,hx⟩
    rw [heq, card_product, IsCyclic.card_orderOf_eq_totient (hg ▸ hd),
      IsCyclic.card_orderOf_eq_totient (hh ▸ hd), pow_two]
  · intro i hi j hj heq
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) heq

/-- Closed form for the squared sizes of the dyadic order layers. -/
theorem totient_sum (e : ℕ) :
    3 * (∑ j ∈ range (e+1), (Nat.totient (2^j))^2) = 4^e+2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.totient_prime_pow_succ Nat.prime_two, pow_succ 4 e]
    have hpow : (2^e : ℕ)^2 = 4^e := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    simp only [Nat.reduceSub, mul_one, hpow, Nat.mul_add, ih]
    omega

theorem three_mul_ties (e : ℕ) (hg : Fintype.card G = 2^e)
    (hh : Fintype.card H = 2^e) :
    3*(ties G H).card = 4^e+2 := by
  rw [ties_eq_sum G H e hg hh, totient_sum]

/-- If the residual stage kills one entire residual group and the product of
the two residual orders is m, the normalized sample space has m * 4^e cells.
One residual pair (the two identities) fails precisely on tied dyadic orders. -/
theorem covered_three_quarters (e m : ℕ) (he : 1 ≤ e) (hm : 2 ≤ m)
    (hg : Fintype.card G = 2^e) (hh : Fintype.card H = 2^e) :
    3 * (m * 4^e) ≤ 4 * (m * 4^e - (ties G H).card) := by
  have hd := three_mul_ties G H e hg hh
  have hp : 4 ≤ 4^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 4) he)
  have hmul : 2 * 4^e ≤ m * 4^e := Nat.mul_le_mul_right _ hm
  omega

theorem equality_iff (e m : ℕ) (he : 1 ≤ e) (hm : 2 ≤ m)
    (hg : Fintype.card G = 2^e) (hh : Fintype.card H = 2^e) :
    4*(m*4^e - (ties G H).card) = 3*(m*4^e) ↔ e=1 ∧ m=2 := by
  have hd := three_mul_ties G H e hg hh
  have hp : 4 ≤ 4^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 4) he)
  have hmul : 2 * 4^e ≤ m * 4^e := Nat.mul_le_mul_right _ hm
  constructor
  · intro h
    have he1 : e=1 := by
      by_contra hn
      have h2 : 2 ≤ e := by omega
      have h16 : 16 ≤ 4^e := Nat.pow_le_pow_right (by decide : 0 < 4) h2
      omega
    subst e
    norm_num at hd h
    omega
  · rintro ⟨rfl,rfl⟩
    norm_num at hd ⊢
    omega

/-- The lower bound as a cardinality of the literal successful outcome set in
the covered residual model. The integer inequality encodes a uniform probability
without axiomatizing probability or using floating-point arithmetic. -/
theorem success_set_lower_bound [DecidableEq G] [DecidableEq H] (m e : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hg : Fintype.card G = 2^e) (hh : Fintype.card H = 2^e) :
    3 * Fintype.card ((G × H) × Fin (m+1)) ≤ 4 * (misses G H m)ᶜ.card := by
  classical
  rw [Finset.card_compl, normalized_space_card G H m e hg hh, card_misses]
  exact covered_three_quarters G H e (m+1) he (by omega) hg hh

end Antiprime.Dyadic

/-! ## Sampling -/
/-! Independent probe amplification and the early-gcd sampler. -/
namespace Antiprime.Sampling

section Repetition
variable {X : Type*} [Fintype X] (miss : X → Prop) [DecidablePred miss]

/-- Failing every trial is choosing a failure in each slot. -/
def allMissEquiv (r : ℕ) :
    {f : Fin r → X // ∀ i, miss (f i)} ≃ (Fin r → {x : X // miss x}) where
  toFun f i := ⟨f.val i, f.property i⟩
  invFun f := ⟨fun i => (f i).val, fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_all_misses (r : ℕ) :
    Fintype.card {f : Fin r → X // ∀ i, miss (f i)} =
      (Fintype.card {x : X // miss x}) ^ r := by
  rw [Fintype.card_congr (allMissEquiv miss r), Fintype.card_fun, Fintype.card_fin]

theorem exact_one_quarter_repeated
    (h : 4 * Fintype.card {x : X // miss x} = Fintype.card X) (r : ℕ) :
    4^r * Fintype.card {f : Fin r → X // ∀ i, miss (f i)} =
      Fintype.card (Fin r → X) := by
  rw [count_all_misses, ← mul_pow, h, Fintype.card_fun, Fintype.card_fin]

theorem at_most_one_quarter_repeated
    (h : 4 * Fintype.card {x : X // miss x} ≤ Fintype.card X) (r : ℕ) :
    4^r * Fintype.card {f : Fin r → X // ∀ i, miss (f i)} ≤
      Fintype.card (Fin r → X) := by
  rw [count_all_misses, ← mul_pow, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left h r
end Repetition

/-- U counts unit/unit draws, V early proper-gcd draws. Double nonunits are discarded. -/
def acceptedProbability (U V : ℚ) : ℚ := (3*U/4 + V)/(U+V)

theorem accepted_excess (U V : ℚ) (h : 0 < U+V) :
    acceptedProbability U V - 3/4 = V/(4*(U+V)) := by
  unfold acceptedProbability
  field_simp [ne_of_gt h]
  ring

theorem strict_when_early_hits (U V : ℚ) (hU : 0 ≤ U) (hV : 0 < V) :
    3/4 < acceptedProbability U V := by
  have h : 0 < U+V := by linarith
  have h' := accepted_excess U V h
  have h'' : 0 < V/(4*(U+V)) := by positivity
  linarith

def familyUnits (s t : ℚ) := (s-1)^2*(t^2-1)
def familyEarly (s t : ℚ) := (s-1)^2 + (2*s-1)*(t^2-1)

theorem counted_family_denominator (s t : ℚ) :
    familyUnits s t + familyEarly s t = (s*t)^2-(2*s-1) := by
  unfold familyUnits familyEarly
  ring

theorem counted_family_probability (s t : ℚ) (hs : 1 < s) (ht : 1 < t) :
    acceptedProbability (familyUnits s t) (familyEarly s t) =
      1 - (s-1)^2*(t^2-1)/(4*((s*t)^2-(2*s-1))) := by
  have ht' : 0 < t^2-1 := by nlinarith [sq_nonneg (t-1)]
  have hs' : 0 < 2*s-1 := by linarith
  have h : 0 < familyUnits s t + familyEarly s t := by
    unfold familyUnits familyEarly
    positivity
  rw [← counted_family_denominator]
  unfold acceptedProbability
  field_simp [ne_of_gt h]
  unfold familyUnits familyEarly
  ring

theorem counted_family_strict (s t : ℚ) (hs : 1 < s) (ht : 1 < t) :
    3/4 < acceptedProbability (familyUnits s t) (familyEarly s t) := by
  have ht' : 0 < t^2-1 := by nlinarith [sq_nonneg (t-1)]
  have hs' : 0 < 2*s-1 := by linarith
  apply strict_when_early_hits
  · unfold familyUnits
    positivity
  · unfold familyEarly
    positivity

end Antiprime.Sampling

/-! ## NormBridge -/
/-! Orders and cyclicity of both local quadratic norm-one groups. -/
namespace Antiprime.NormBridge

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]

/-- For a quadratic finite-field extension, the kernel of the actual field norm
on units is cyclic and has |K|+1 elements. -/
theorem nonsplit [FiniteDimensional K L] (hd : Module.finrank K L = 2) :
    IsCyclic (Units.map (Algebra.norm K (S := L))).ker ∧
    Nat.card (Units.map (Algebra.norm K (S := L))).ker = Nat.card K + 1 := by
  refine ⟨inferInstance, ?_⟩
  have normCount := Subgroup.card_ker_mul_card_of_surjective
    (FiniteField.unitsMap_norm_surjective K L)
  rw [Nat.card_units, Nat.card_units] at normCount
  have := Fintype.ofFinite K
  have := Fintype.ofFinite L
  have fieldCount : Nat.card L = (Nat.card K)^2 := by
    simp only [Nat.card_eq_fintype_card]
    rw [Module.card_eq_pow_finrank (K := K), hd]
  rw [fieldCount] at normCount
  have cardBig : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have identity : (Nat.card K+1)*(Nat.card K-1) = (Nat.card K)^2-1 := by
    zify [show 1 ≤ Nat.card K by omega, show 1 ≤ (Nat.card K)^2 by nlinarith] at *
    nlinarith
  exact Nat.mul_right_cancel (by omega : 0 < Nat.card K-1) (normCount.trans identity.symm)

/-- The norm of a split unit is the product of its two coordinates. Its
kernel is parameterized without duplication by x ↦ (x,x⁻¹). -/
def splitNorm : (Kˣ × Kˣ) →* Kˣ :=
  (MonoidHom.fst Kˣ Kˣ) * (MonoidHom.snd Kˣ Kˣ)

noncomputable def splitEquiv : Kˣ ≃* (splitNorm K).ker where
  toFun x := ⟨(x, x⁻¹), by simp [splitNorm,MonoidHom.mem_ker]⟩
  invFun z := z.1.1
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := z.property
      change z.1.1*z.1.2 = 1 at h
      exact inv_eq_of_mul_eq_one_right h
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp [mul_comm]

theorem split :
    IsCyclic (splitNorm K).ker ∧ Nat.card (splitNorm K).ker = Nat.card K-1 := by
  constructor
  · exact (splitEquiv K).isCyclic.mp inferInstance
  · rw [← Nat.card_congr (splitEquiv K).toEquiv, Nat.card_units]

end Antiprime.NormBridge

/-! ## Uniform -/
/-!
Uniformity of the norm-one sampler. The field lemma is the quadratic case of
Hilbert's theorem 90, with explicit preimages. The split case is projection
onto the first coordinate of (x/y,y/x).
-/
namespace AntiprimeSampling

/-- Translation identifies the output fibers of a surjective group homomorphism. -/
theorem equal_fibers {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (u v : H) :
    Nat.card (f ⁻¹' {u}) = Nat.card (f ⁻¹' {v}) :=
  Nat.card_congr (MonoidHom.fiberEquivOfSurjective hf u v)

/-- On split units the first coordinate of w / conjugate(w) is x/y.
The second coordinate is its inverse, so the first parameterizes the target. -/
def splitMap (G : Type*) [CommGroup G] : (G × G) →* G where
  toFun w := w.1 / w.2
  map_one' := by simp
  map_mul' a b := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem splitMap_surjective (G : Type*) [CommGroup G] :
    Function.Surjective (splitMap G) := fun z => ⟨(z,1), by simp [splitMap]⟩

/-- The nonsplit sampler attains every norm-one point in a field with a
nonidentity involution. The two witness formulas are 1+z and x−σ(x). -/
theorem field_preimage {F : Type*} [Field F] (σ : F ≃+* F)
    (hσ : Function.Involutive σ) (hne : ∃ x : F, σ x ≠ x)
    (z : F) (hz : z * σ z = 1) :
    ∃ w : F, w ≠ 0 ∧ w / σ w = z := by
  by_cases h : 1 + z = 0
  · obtain ⟨x, hx⟩ := hne
    have hn : x - σ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    refine ⟨x - σ x, hn, ?_⟩
    apply (div_eq_iff ((map_ne_zero_iff σ σ.injective).2 hn)).2
    have hzneg : z = -1 := by rw [add_comm] at h; exact eq_neg_of_add_eq_zero_left h
    rw [map_sub, hσ, hzneg]
    ring
  · refine ⟨1 + z, h, ?_⟩
    apply (div_eq_iff ((map_ne_zero_iff σ σ.injective).2 h)).2
    rw [map_add, map_one, mul_add, hz, mul_one, add_comm]

/-- Sending a unit to w / σ(w) preserves multiplication. -/
def fieldMap {F : Type*} [Field F] (σ : F ≃+* F) : Fˣ →* Fˣ where
  toFun w := w / Units.map σ.toMonoidHom w
  map_one' := by simp
  map_mul' a b := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem fieldMap_apply {F : Type*} [Field F] (σ : F ≃+* F) (w : Fˣ) :
    ((fieldMap σ w : Fˣ) : F) = (w : F) / σ (w : F) := by
  simp [fieldMap, div_eq_mul_inv]

/-- The image is precisely the norm-one units. -/
theorem fieldMap_range {F : Type*} [Field F] (σ : F ≃+* F)
    (hσ : Function.Involutive σ) (hne : ∃ x : F, σ x ≠ x) (z : Fˣ) :
    z ∈ Set.range (fieldMap σ) ↔ (z : F) * σ (z : F) = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [fieldMap_apply, map_div₀, hσ]
    have hs : σ (w : F) ≠ 0 := (map_ne_zero_iff σ σ.injective).2 w.ne_zero
    simp [div_eq_mul_inv, w.ne_zero, hs, mul_comm, mul_left_comm]
  · intro hz
    obtain ⟨w, hw, hq⟩ := field_preimage σ hσ hne z hz
    exact ⟨Units.mk0 w hw, Units.ext (by simpa only [fieldMap_apply, Units.val_mk0] using hq)⟩

/-- In particular a uniform unit sample gives equally many preimages to each
norm-one point. This cardinal statement applies directly to finite fields. -/
theorem field_uniform {F : Type*} [Field F] (σ : F ≃+* F)
    (hσ : Function.Involutive σ) (hne : ∃ x : F, σ x ≠ x)
    (x y : Fˣ) (hx : (x : F) * σ (x : F) = 1) (hy : (y : F) * σ (y : F) = 1) :
    Nat.card ((fieldMap σ) ⁻¹' {x}) = Nat.card ((fieldMap σ) ⁻¹' {y}) := by
  obtain ⟨a, rfl⟩ := (fieldMap_range σ hσ hne x).2 hx
  obtain ⟨b, rfl⟩ := (fieldMap_range σ hσ hne y).2 hy
  exact Nat.card_congr ((fieldMap σ).fiberEquiv a b)


/-- Split both coefficients of x+y*t by the Chinese remainder isomorphism. -/
def quadCRT {p q : ℕ} (h : p.Coprime q) :
    (ZMod (p*q) × ZMod (p*q)) ≃ (ZMod p × ZMod p) × (ZMod q × ZMod q) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

/-- Exact counting formulation of independence of the CRT components of a
uniform pair of coefficients. P and Q can be arbitrary local events. -/
theorem quadCRT_count {p q : ℕ} (h : p.Coprime q)
    (P : ZMod p × ZMod p → Prop) (Q : ZMod q × ZMod q → Prop) :
    Nat.card {w // P ((quadCRT h w).1) ∧ Q ((quadCRT h w).2)} =
      Nat.card {v // P v} * Nat.card {v // Q v} := by
  let e := (Equiv.subtypeEquivOfSubtype (p := fun v => P v.1 ∧ Q v.2) (quadCRT h)).trans
    (Equiv.subtypeProdEquivProd (p := P) (q := Q))
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- The coordinate formula for the norm of x+y*t when t²=D. -/
def quadNorm {R : Type*} [CommRing R] (D : R) (w : R × R) : R :=
  w.1*w.1 - D*w.2*w.2

/-- Conditioning on unit norm imposes one independent unit condition per side. -/
theorem quadCRT_unitNorm {p q : ℕ} (h : p.Coprime q) (D : ZMod (p*q))
    (w : ZMod (p*q) × ZMod (p*q)) :
    IsUnit (quadNorm D w) ↔
      IsUnit (quadNorm ((ZMod.chineseRemainder h D).1) ((quadCRT h w).1)) ∧
      IsUnit (quadNorm ((ZMod.chineseRemainder h D).2) ((quadCRT h w).2)) := by
  let f := ZMod.chineseRemainder h
  rw [← isUnit_map_iff f (quadNorm D w), Prod.isUnit_iff]
  simp only [quadNorm, map_sub, map_mul]
  rfl

/-- Every uniform unit-norm input corresponds bijectively to an independent
pair of local unit-norm inputs. This is the CRT step used before Hilbert 90. -/
def quadCRT_units {p q : ℕ} (h : p.Coprime q) (D : ZMod (p*q)) :
    {w // IsUnit (quadNorm D w)} ≃
      {a // IsUnit (quadNorm ((ZMod.chineseRemainder h D).1) a)} ×
      {b // IsUnit (quadNorm ((ZMod.chineseRemainder h D).2) b)} :=
  ((quadCRT h).subtypeEquiv (fun w => quadCRT_unitNorm h D w)).trans
    Equiv.subtypeProdEquivProd

end AntiprimeSampling

/-! ## Counterexample -/
/-!
# A 16-bit counterexample to a uniform 3/4 guarantee

Use D=2 and N=197·199. Both local norm-one groups have order 198.
The tests occur at exponents 9801, 19602 and 39204, followed by
optional multiples of 39204. Generator indices run from 0 to 197.
-/ 
namespace Antiprimes.Counterexample

set_option maxRecDepth 8192

theorem modulus_and_width :
    Nat.Prime 197 ∧ Nat.Prime 199 ∧ 197*199=39203 ∧
    2^15 ≤ (39203:ℕ) ∧ (39203:ℕ) < 2^16 := by norm_num

private instance : Fact (Nat.Prime 197) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩

theorem symbols :
    legendreSym 197 2 = -1 ∧ legendreSym 199 2 = 1 ∧ jacobiSym 2 39203 = -1 := by
  norm_num

def splitAt (e i j : ℕ) : Bool :=
  decide (198 ∣ e*i) != decide (198 ∣ e*j)

/-- The extra integers may be arbitrary multiples of the public exponent.
This includes every residual prime-power budget of the implemented probe. -/
def trial (extra : List ℕ) (i j : ℕ) : Bool :=
  splitAt 9801 i j || splitAt 19602 i j || splitAt 39204 i j ||
    extra.any (fun m => splitAt (39204*m) i j)

theorem trial_iff (extra : List ℕ) (i j : ℕ) :
    trial extra i j = (decide (2 ∣ i) != decide (2 ∣ j)) := by
  have first (x : ℕ) : (198 ∣ 9801*x) ↔ 2 ∣ x := by omega
  have end₁ (x : ℕ) : 198 ∣ 19602*x := ⟨99*x, by ring⟩
  have end₂ (x : ℕ) : 198 ∣ 39204*x := ⟨198*x, by ring⟩
  have more (m x : ℕ) : 198 ∣ 39204*m*x := ⟨198*m*x, by ring⟩
  simp [trial, splitAt, first, end₁, end₂, more]

/-- Precisely 99 of the 198 possible generator indices are even and 99 odd. -/
theorem parity_counts :
    (List.range 198).countP (fun j => decide (2 ∣ j)) = 99 ∧
    (List.range 198).countP (fun j => decide (¬2 ∣ j)) = 99 := by decide

theorem exactly_half_per_left (extra : List ℕ) (i : ℕ) :
    (List.range 198).countP (trial extra i) = 99 := by
  by_cases h : 2 ∣ i
  · have funEq : trial extra i = (fun j => decide (¬2 ∣ j)) := by
      funext j; rw [trial_iff]; by_cases hj : 2 ∣ j <;> simp only [h, hj, decide_true, decide_false, not_true_eq_false, not_false_eq_true] <;> decide
    rw [funEq]; exact parity_counts.2
  · have funEq : trial extra i = (fun j => decide (2 ∣ j)) := by
      funext j; rw [trial_iff]; by_cases hj : 2 ∣ j <;> simp only [h, hj, decide_true, decide_false] <;> decide
    rw [funEq]; exact parity_counts.1

theorem exact_uniform_probability (extra : List ℕ) :
    (((List.range 198).map (fun i => (List.range 198).countP (trial extra i))).sum : ℚ)
      / (198*198) = 1/2 := by
  simp_rw [exactly_half_per_left]
  have hh : ((List.range 198).map (fun _ => 99)).sum = 19602 := by decide
  rw [hh]
  norm_num

/-- Given counts of units and nonunits at the two local components, this is
the probability per counted attempt: exclusive nonunits split immediately,
both units pass to the conditional chain, and two nonunits are retried. -/
def counted (ua na ub nb chain : ℚ) : ℚ :=
  (ua*nb + na*ub + ua*ub*chain)/(ua*nb + na*ub + ua*ub)

theorem counted_examples :
    counted (197^2-1) 1 ((199-1)^2) (2*199-1) (1/2)
      = 1960001/3880997 ∧
    (1960001/3880997:ℚ) < 3/4 ∧
    counted ((7-1)^2) (2*7-1) (11^2-1) 1 (3/4) = 403/493 ∧
    (3/4:ℚ) < 403/493 := by norm_num [counted]

/-- Count raw parameter pairs with zero norm, working directly in F_p[t]/(t²-2). -/
def normZeroCount (p : ℕ) :=
  ((List.range p).map fun y => (List.range p).countP fun x =>
    decide ((x*x)%p = (2*y*y)%p)).sum

set_option maxHeartbeats 20000000 in
theorem ring_nonunit_counts :
    normZeroCount 197 = 1 ∧ normZeroCount 199 = 397 ∧
    normZeroCount 7 = 13 ∧ normZeroCount 11 = 1 := by decide +kernel

private def mulPair (p : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1*y.1+2*x.2*y.2)%p, (x.1*y.2+x.2*y.1)%p)

/-- Exponentiation by repeated squaring, processing most-significant bit first. -/
private def bitPower (p : ℕ) (x : ℕ × ℕ) (bits : List Bool) : ℕ × ℕ :=
  bits.foldl (fun z bit =>
    let zz := mulPair p z z
    if bit then mulPair p zz x else zz) (1,0)

private def oddBits : List Bool :=
  [true,false,false,true,true,false,false,true,false,false,true,false,false,true]

theorem public_odd_exponent :
    oddBits.foldl (fun z b => 2*z + (if b then 1 else 0)) 0 = 9801 ∧
    4*9801 = 39204 ∧ 39203 + 1 = 39204 := by decide

/-- Direct histogram on all local ring points. Counts norm-one points whose
9801st power equals 1, equals -1, or equals some other value respectively. -/
def ringHistogram (p : ℕ) : ℕ × ℕ × ℕ :=
  (List.range p).foldl (fun stats y =>
    (List.range p).foldl (fun acc x =>
      if (x*x)%p != (2*y*y+1)%p then acc else
        let z := bitPower p (x,y) oddBits
        if z == (1,0) then (acc.1+1,acc.2) else
        if z == (p-1,0) then (acc.1,acc.2.1+1,acc.2.2) else
          (acc.1,acc.2.1,acc.2.2+1)) stats) (0,0,0)

set_option maxHeartbeats 20000000 in
theorem concrete_ring_histograms :
    ringHistogram 197 = (99,99,0) ∧ ringHistogram 199 = (99,99,0) ∧
    mulPair 197 (196,0) (196,0) = (1,0) ∧
    mulPair 199 (198,0) (198,0) = (1,0) := by decide +kernel

end Antiprimes.Counterexample

/-! ## Residual -/
/-!
# Shared-order cancellation by a public exponent

These results are independent of the aligned prime family. For signed local
orders p−ε, q−η with ε,η ∈ {1,−1}, the gcd of each local order with the
public exponent E=pq−εη equals the common gcd. On finite cyclic groups of
these sizes we compute exact image cardinalities and every nonempty fiber.
-/

namespace Antiprimes.Residual

private theorem gcd_left (p q e f : ℤ) (he : e = 1 ∨ e = -1) :
    (p-e).gcd (p*q-e*f) = (p-e).gcd (q-f) := by
  rw [show p*q-e*f = e*(q-f) + q*(p-e) by ring,Int.gcd_add_mul_right_right]
  rcases he with rfl | rfl <;> simp
  rw [show f-q = -(q-f) by ring, Int.gcd_neg]

theorem signed_gcd (p q e f : ℤ) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    (p-e).gcd (p*q-e*f) = (p-e).gcd (q-f) ∧
    (q-f).gcd (p*q-e*f) = (p-e).gcd (q-f) := by
  refine ⟨gcd_left p q e f he,?_⟩
  rw [mul_comm p q,mul_comm e f,gcd_left q p f e hf, Int.gcd_comm]

/-- Every attainable output of a power map has exactly gcd(|G|,n) preimages. -/
theorem equal_power_fibers {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (n : ℕ) (x : G) :
    Nat.card {z : G // z ^ n = x ^ n} = (Nat.card G).gcd n := by
  let F : G →* G := powMonoidHom n
  calc
    Nat.card {z : G // z ^ n = x ^ n} = Nat.card F.ker := Nat.card_congr (F.fiberEquivKer x)
    _ = _ := IsCyclic.card_powMonoidHom_ker G n

/-- Joint cardinalities reveal exactly what is lost by taking the public power.
The local groups may be any finite cyclic groups of the stated cardinalities.
All signs and primes are supplied only to the correctness statement; the map
itself is exponentiation. -/
theorem public_power_structure (p q e f : ℤ) (he : e = 1 ∨ e = -1)
    (hf : f = 1 ∨ f = -1) {G H : Type*}
    [CommGroup G] [Finite G] [IsCyclic G] [CommGroup H] [Finite H] [IsCyclic H]
    (hG : Nat.card G = (p-e).natAbs) (hH : Nat.card H = (q-f).natAbs) :
    let E := (p*q-e*f).natAbs
    let g := (p-e).gcd (q-f)
    let P : G →* G := powMonoidHom E
    let Q : H →* H := powMonoidHom E
    Nat.card P.range = Nat.card G / g ∧
    Nat.card Q.range = Nat.card H / g ∧
    (Nat.card P.range).Coprime (Nat.card Q.range) ∧
    (∀ x : G, Nat.card {z : G // z^E = x^E} = g) ∧
    (∀ y : H, Nat.card {w : H // w^E = y^E} = g) := by
  dsimp only
  let E := (p*q-e*f).natAbs
  let g := (p-e).gcd (q-f)
  have ⟨h₁,h₂⟩ := signed_gcd p q e f he hf
  have dG : (Nat.card G).gcd E = g := by rw [hG]; exact h₁
  have dH : (Nat.card H).gcd E = g := by rw [hH]; exact h₂
  have dg : (Nat.card G).gcd (Nat.card H) = g := by rw [hG,hH]; rfl
  have rG : Nat.card (powMonoidHom E : G →* G).range = Nat.card G/g := by
    rw [IsCyclic.card_powMonoidHom_range,dG]
  have rH : Nat.card (powMonoidHom E : H →* H).range = Nat.card H/g := by
    rw [IsCyclic.card_powMonoidHom_range,dH]
  refine ⟨rG,rH,?_,fun x => (equal_power_fibers E x).trans dG,
                     fun y => (equal_power_fibers E y).trans dH⟩
  rw [rG,rH,←dg]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ Nat.card_pos)

end Antiprimes.Residual

/-! ## Stage -/
/-! # Separating coprime residual orders by cumulative prime powers

Each checkpoint is a genuine cumulative exponent. A split means that one group
element powers to the identity and the other does not. The characterization
below holds for any finite list of prime powers, including repeated primes,
and also characterizes rejection on budgets that cover neither full group.
-/
namespace Antiprime.Stage

def separates (P Q : Prop) : Prop := (P ∧ ¬Q) ∨ (Q ∧ ¬P)

def primePower (v : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ v = p^j

/-- Cumulative exponents, including the initial checkpoint. -/
def checkpoints (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | s :: ss => m :: checkpoints (m*s) ss

theorem no_simultaneous_death {u v m s : ℕ} (hco : u.Coprime v) (hs : primePower s)
    (hu : u ∣ m*s) (hv : v ∣ m*s) : u ∣ m ∨ v ∣ m := by
  obtain ⟨p,j,hp,rfl⟩ := hs
  by_cases hpu : p ∣ u
  · have hnv : ¬p ∣ v := fun hv' => hp.ne_one (Nat.eq_one_of_dvd_coprimes hco hpu hv')
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hnv).symm.pow_right j).dvd_of_dvd_mul_right hv)
  · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right j).dvd_of_dvd_mul_right hu)

/-- Necessary and sufficient for a separation: some order dies by the budget
and both were not already dead at the starting checkpoint. -/
theorem checkpoints_separate_iff {u v : ℕ} (hco : u.Coprime v) (m : ℕ)
    (steps : List ℕ) (hs : ∀ z ∈ steps, primePower z) :
    (∃ k ∈ checkpoints m steps, separates (u ∣ k) (v ∣ k)) ↔
      ((u ∣ m * steps.prod ∨ v ∣ m * steps.prod) ∧ ¬(u ∣ m ∧ v ∣ m)) := by
  induction steps generalizing m with
  | nil => simp [checkpoints, separates]; tauto
  | cons s ss ih =>
    have hprime := hs s (by simp)
    have hrest : ∀ z ∈ ss, primePower z := fun z hz => hs z (by simp [hz])
    have hnext := ih (m*s) hrest
    have hsplit : (∃ k ∈ checkpoints m (s::ss), separates (u ∣ k) (v ∣ k)) ↔
        separates (u ∣ m) (v ∣ m) ∨ (∃ k ∈ checkpoints (m*s) ss, separates (u ∣ k) (v ∣ k)) := by
      simp only [checkpoints, List.mem_cons]
      constructor
      · rintro ⟨k,h | h,hk⟩
        · exact Or.inl (h ▸ hk)
        · exact Or.inr ⟨k,h,hk⟩
      · rintro (h | ⟨k,h,hk⟩)
        · exact ⟨m,Or.inl rfl,h⟩
        · exact ⟨k,Or.inr h,hk⟩
    rw [hsplit, hnext, List.prod_cons, ← Nat.mul_assoc]
    have hu : u ∣ m → u ∣ m*s := fun h => dvd_mul_of_dvd_left h _
    have hv : v ∣ m → v ∣ m*s := fun h => dvd_mul_of_dvd_left h _
    have huf : u ∣ m*s → u ∣ (m*s)*ss.prod := fun h => dvd_mul_of_dvd_left h _
    have hvf : v ∣ m*s → v ∣ (m*s)*ss.prod := fun h => dvd_mul_of_dvd_left h _
    have hno := @no_simultaneous_death u v m s hco hprime
    constructor
    · rintro ((⟨hu0,hv0⟩ | ⟨hv0,hu0⟩) | ⟨hf,hn⟩)
      · exact ⟨Or.inl (huf (hu hu0)), fun h => hv0 h.2⟩
      · exact ⟨Or.inr (hvf (hv hv0)), fun h => hu0 h.1⟩
      · exact ⟨hf, fun h => hn ⟨hu h.1,hv h.2⟩⟩
    · rintro ⟨hf,hn⟩
      by_cases hu0 : u ∣ m
      · exact Or.inl (Or.inl ⟨hu0,fun h => hn ⟨hu0,h⟩⟩)
      by_cases hv0 : v ∣ m
      · exact Or.inl (Or.inr ⟨hv0,hu0⟩)
      exact Or.inr ⟨hf, fun h => (hno h.1 h.2).elim hu0 hv0⟩

/-- A covered residual group makes the algorithm split exactly when at least
one of the initial group points is nonidentity. -/
theorem covered_group_checkpoints {G H : Type*} [Group G] [Group H] (x : G) (y : H)
    {a b : ℕ} (hco : a.Coprime b) (hx : orderOf x ∣ a) (hy : orderOf y ∣ b)
    (steps : List ℕ) (hs : ∀ z ∈ steps, primePower z) (cover : a ∣ steps.prod ∨ b ∣ steps.prod) :
    (∃ k ∈ checkpoints 1 steps, separates (x^k=1) (y^k=1)) ↔
       ¬(x=1 ∧ y=1) := by
  have elementCoprime := (hco.of_dvd_left hx).of_dvd_right hy
  have h := checkpoints_separate_iff elementCoprime 1 steps hs
  simp only [Nat.one_mul, orderOf_dvd_iff_pow_eq_one, pow_one] at h
  have dies : x^steps.prod = 1 ∨ y^steps.prod = 1 := by
    rcases cover with h | h
    · exact Or.inl (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans hx h))
    · exact Or.inr (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans hy h))
  simpa only [dies, true_and] using h

end Antiprime.Stage

/-! ## ActualGroups -/
/-! Exact success probability on the elements of two finite cyclic groups.
This transports the exponent-index computation through generator-power bijections. -/
namespace Antiprimes.ActualGroups

open Family

private noncomputable def powerEquiv {G : Type*} [Group G] [Fintype G] (g : G)
    (n : ℕ) (hord : orderOf g = n) (hcard : Fintype.card G = n) : Fin n ≃ G :=
  Equiv.ofBijective (fun i : Fin n => g ^ i.val) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, by simp [hcard]⟩
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) _ _ hij
    · simp [hord]
    · simp [hord]

/-- The two tested powers are the odd part of the public exponent, and twice
that odd part. A split means exactly one side equals the identity. -/
def groupChain {G H : Type*} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
    (k : ℕ) (z : G × H) : Bool :=
  let t := oddPart k * multiplier k
  (decide (z.1^t = 1) != decide (z.2^t = 1)) ||
  (decide (z.1^(2*t) = 1) != decide (z.2^(2*t) = 1))

/-- A uniformly chosen pair of actual group elements succeeds exactly 3/4 of
the time. No generators or coordinate choices appear in the statement. -/
theorem three_quarters (G H : Type*) [Group G] [Group H] [IsCyclic G] [IsCyclic H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (k : ℕ)
    (hcG : Nat.card G = oddPart k*2) (hcH : Nat.card H = oddPart k*4) :
    (((Finset.univ : Finset (G × H)).filter (fun z => groupChain k z)).card : ℚ) /
      Fintype.card (G × H) = 3/4 := by
  have hG : Fintype.card G = oddPart k * 2 := by simpa using hcG
  have hH : Fintype.card H = oddPart k * 4 := by simpa using hcH
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  obtain ⟨h, hh⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic H)
  let eG := powerEquiv g _ (hg.trans hcG) hG
  let eH := powerEquiv h _ (hh.trans hcH) hH
  let e := eG.prodCongr eH
  have onPowers (z : Fin (oddPart k*2) × Fin (oddPart k*4)) :
      groupChain k (e z) = chain k z.1.val z.2.val := by
    let t := oddPart k*multiplier k
    change ((decide ((g^z.1.val)^t = 1) != decide ((h^z.2.val)^t = 1)) ||
        (decide ((g^z.1.val)^(2*t) = 1) != decide ((h^z.2.val)^(2*t) = 1))) = _
    rw [Family.cyclic_identity_test g h k _ _ _ (hg.trans hcG) (hh.trans hcH),
        Family.cyclic_identity_test g h k _ _ _ (hg.trans hcG) (hh.trans hcH)]
    rfl
  have cardEq :
      ((Finset.univ : Finset (G × H)).filter (fun z => groupChain k z)).card =
      ((Finset.univ : Finset (Fin (oddPart k*2) × Fin (oddPart k*4))).filter
        (fun z => chain k z.1.val z.2.val)).card := by
    simp only [Finset.card_filter]
    let f : (G × H) → ℕ := fun z => if groupChain k z then 1 else 0
    change (∑ z, f z) = _
    rw [← e.sum_comp f]
    simp only [f, onPowers]
  rw [cardEq, ← Fintype.card_congr e]
  exact Family.three_quarters k

end Antiprimes.ActualGroups

/-! ## Classification -/
/-! Classification of the concrete quadratic algebra K[t]/(t²-D). -/
namespace Antiprime.Classification

variable {K : Type*} [Field K]

/-- Evaluation at the two distinct roots, with the interpolation inverse. -/
noncomputable def splitAt {D : K} (r : K) (hr : r^2 = D) (hr0 : r ≠ 0)
    (h2 : (2 : K) ≠ 0) : QuadraticAlgebra K D 0 ≃+* K × K where
  toFun z := (z.re + r*z.im,z.re-r*z.im)
  invFun z := ⟨(z.1+z.2)/2, (z.1-z.2)/(2*r)⟩
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring
  map_add' z w := by ext <;> simp <;> ring
  map_mul' z w := by ext <;> simp [← hr] <;> ring

theorem split_star {D : K} (r : K) (hr : r^2=D) (hr0 : r ≠ 0) (h2 : (2:K) ≠ 0)
    (z : QuadraticAlgebra K D 0) :
    splitAt r hr hr0 h2 (star z) = (splitAt r hr hr0 h2 z).swap := by
  ext <;> simp [splitAt,sub_eq_add_neg]

theorem split_norm {D : K} (r : K) (hr : r^2=D) (hr0 : r ≠ 0) (h2 : (2:K) ≠ 0)
    (z : QuadraticAlgebra K D 0) :
    z.norm = (splitAt r hr hr0 h2 z).1 * (splitAt r hr hr0 h2 z).2 := by
  simp [splitAt, QuadraticAlgebra.norm_def, ← hr]
  ring

theorem algebra_norm_is_coordinate_norm {D : K} (z : QuadraticAlgebra K D 0) :
    Algebra.norm K z = z.norm := by
  exact QuadraticAlgebra.det_toLinearMap_eq_norm z

/-- A nonsquare discriminant produces a genuine field of dimension two. -/
theorem nonsquare_field {D : K} (hd : ¬IsSquare D) :
    IsField (QuadraticAlgebra K D 0) ∧
      Module.finrank K (QuadraticAlgebra K D 0) = 2 := by
  let : Fact (¬IsSquare D) := ⟨hd⟩
  exact ⟨Field.toIsField _, QuadraticAlgebra.finrank_eq_two ..⟩

theorem nonsplit_two (p : ℕ) [Fact p.Prime] (h : legendreSym p 2 = -1) :
    IsField (QuadraticAlgebra (ZMod p) 2 0) ∧
    Module.finrank (ZMod p) (QuadraticAlgebra (ZMod p) 2 0) = 2 := by
  apply nonsquare_field
  simpa using ((legendreSym.eq_neg_one_iff p).mp h)

theorem split_two (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (h : legendreSym p 2 = 1) :
    ∃ (r : ZMod p) (hr : r^2=2) (hr0 : r ≠ 0),
      ∀ z : QuadraticAlgebra (ZMod p) 2 0,
        splitAt r hr hr0 h2 (star z) = (splitAt r hr hr0 h2 z).swap ∧
        z.norm = (splitAt r hr hr0 h2 z).1*(splitAt r hr hr0 h2 z).2 := by
  have hs : IsSquare (2 : ZMod p) := by
    have hh : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa using h2
    simpa using (legendreSym.eq_one_iff p hh).mp h
  obtain ⟨r,h⟩ := hs
  have hr : r^2=2 := by simpa only [pow_two] using h.symm
  have hr0 : r ≠ 0 := by
    intro hz
    simp [hz] at hr
    exact h2 hr.symm
  exact ⟨r,hr,hr0, fun z => ⟨split_star r hr hr0 h2 z, split_norm r hr hr0 h2 z⟩⟩

end Antiprime.Classification

/-! ## Rates -/
namespace Antiprime.Rates

/-- Exact uniform success for residual order product two. -/
def ratioTwo (e : ℕ) : ℚ := 5/6 - 1/(3*(4:ℚ)^e)

theorem ratioTwo_from_card
    (G H : Type*) [Group G] [Fintype G] [IsCyclic G] [Group H] [Fintype H] [IsCyclic H]
    (e : ℕ) (hg : Fintype.card G=2^e) (hh : Fintype.card H=2^e) :
    1 - ((Dyadic.ties G H).card : ℚ)/(2*4^e) = ratioTwo e := by
  have h : 3 * ((Dyadic.ties G H).card : ℚ) = (4:ℚ)^e + 2 := by
    exact_mod_cast Dyadic.three_mul_ties G H e hg hh
  unfold ratioTwo
  field_simp
  linarith

theorem ratioTwo_first : ratioTwo 1 = 3/4 := by norm_num [ratioTwo]

theorem ratioTwo_increases (e : ℕ) : ratioTwo e < ratioTwo (e+1) := by
  unfold ratioTwo
  rw [pow_succ]
  have h : 0 < (4:ℚ)^e := by positivity
  field_simp
  linarith

theorem sharp_lower_for_all_powers (e : ℕ) (he : 1 ≤ e) : 3/4 ≤ ratioTwo e := by
  rw [← ratioTwo_first]
  exact (strictMono_nat_of_lt_succ ratioTwo_increases).monotone he

end Antiprime.Rates

/-! ## Twin -/
/-! The equal-order exception is recognized by a square test. -/
namespace Antiprime.Twin

theorem equal_shifted_orders {p q mp mq : ℕ} (hpq : q < p)
    (hmp : mp+1=p ∨ mp=p+1) (hmq : mq+1=q ∨ mq=q+1) (same : mp=mq) :
    p = q+2 ∧ p*q+1=(q+1)^2 := by
  have h : p = q+2 := by omega
  exact ⟨h, by rw [h]; ring⟩

theorem square_split {n t : ℕ} (ht : 2 < t) (hsq : n+1=t^2) :
    1 < t-1 ∧ (t-1)*(t+1)=n := by
  constructor
  · omega
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at *
    have h : v*(v+1+1)+1=(v+1)^2 := by ring
    omega

theorem trivial_residual {a b g mp mq : ℕ} (left : mp=g*a)
    (right : mq=g*b) (one : a*b=1) : mp=mq := by
  simp [left,right,Nat.eq_one_of_mul_eq_one_right one,Nat.eq_one_of_mul_eq_one_left one]

/-- The inexpensive precheck used by the strengthened one-probe theorem. -/
def twinSplit (n : ℕ) : Option (ℕ × ℕ) :=
  let t := Nat.sqrt (n+1)
  if 2 < t ∧ t^2=n+1 then some (t-1,t+1) else none

theorem precheck_hits {p q : ℕ} (hq : 1 < q) (hp : p=q+2) :
    twinSplit (p*q) = some (q,p) := by
  subst p
  have hs : (q+2)*q+1=(q+1)^2 := by ring
  simp [twinSplit,hs,Nat.sqrt_eq',show 2 < q+1 by omega]

/-- In the covered uniform model, the square test handles the entire residual
product-one exception. Every other input has at least three quarters successes. -/
theorem one_probe_with_precheck
    (G H : Type*) [Group G] [Fintype G] [IsCyclic G] [Group H] [Fintype H] [IsCyclic H]
    {p q mp mq a b g e : ℕ} (hpq : q < p) (hq : 1 < q)
    (hmp : mp+1=p ∨ mp=p+1) (hmq : mq+1=q ∨ mq=q+1)
    (left : mp=g*a) (right : mq=g*b) (ha : 0<a) (hb : 0<b)
    (he : 1≤e) (hg : Fintype.card G=2^e) (hh : Fintype.card H=2^e) :
    twinSplit (p*q) = some (q,p) ∨
    3*(a*b*4^e) ≤ 4*(a*b*4^e-(Antiprime.Dyadic.ties G H).card) := by
  by_cases one : a*b=1
  · exact Or.inl (precheck_hits hq
      (equal_shifted_orders hpq hmp hmq (trivial_residual left right one)).1)
  · have hpos := Nat.mul_pos ha hb
    exact Or.inr (Antiprime.Dyadic.covered_three_quarters G H e (a*b) he (by omega) hg hh)

theorem sharp_16bit_example :
    Nat.Prime 167 ∧ Nat.Prime 331 ∧ 167*331=55277 ∧
    2^15 ≤ (55277:ℕ) ∧ (55277:ℕ) < 2^16 ∧
    167=8*20+7 ∧ 331=2*167-3 ∧ 235^2 < (55277:ℕ)+1 ∧ (55277:ℕ)+1 < 236^2 := by
  norm_num

end Antiprime.Twin

/-! ## GeneralBudget -/
/-! A public stage bound for every product below an even bit-width upper limit.
We check both the divisibility reason for a split and the two-sample bound
in the uniform, covered residual model of Dyadic. -/
namespace Antiprime.Budget

/-- lcm of the integers from 1 through the budget. -/
def coveredLcm (L : ℕ) : ℕ := (Finset.Icc 1 L).lcm id

/-- The signed local order attached to the smaller prime has cofactor at most
2^(h-1). Either order sign gives an even local order bounded by q+1. -/
theorem residual_le_and_dvd {p q mq mp h : ℕ}
    (hh : 1 ≤ h) (hpq : q ≤ p) (hbits : p*q < 2^(2*h))
    (hmq : 0 < mq) (hsize : mq ≤ q+1) (hq2 : 2 ∣ mq) (hp2 : 2 ∣ mp) :
    mq / mq.gcd mp ≤ 2^(h-1) ∧ mq / mq.gcd mp ∣ coveredLcm (2^(h-1)) := by
  have hq : q < 2^h := by
    by_contra! bad
    have b := Nat.mul_le_mul bad bad
    have b' := Nat.mul_le_mul_right q hpq
    have eq : 2^(2*h) = (2^h : ℕ)*(2^h) := by rw [two_mul, pow_add]
    rw [eq] at hbits
    exact Nat.not_le_of_gt hbits (b.trans b')
  have hp : (2^h : ℕ) = 2^(h-1)*2 := by
    calc
      2^h = 2^((h-1)+1) := congrArg (fun j : ℕ => (2:ℕ)^j) (Nat.sub_add_cancel hh).symm
      _ = _ := pow_succ _ _
  have gdPos := Nat.gcd_pos_of_pos_left mp hmq
  have gd2 := Nat.le_of_dvd gdPos (Nat.dvd_gcd hq2 hp2)
  have lb := Nat.div_pos (Nat.gcd_le_left mp hmq) gdPos
  have bound : mq / mq.gcd mp ≤ 2^(h-1) := by
    calc
      mq / mq.gcd mp ≤ mq / 2 := Nat.div_le_div_left gd2 (by decide)
      _ ≤ (2^h)/2 := Nat.div_le_div_right (hsize.trans hq)
      _ = 2^(h-1) := by rw [hp, Nat.mul_div_cancel _ (by decide)]
  exact ⟨bound, Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨lb,bound⟩)⟩

/-- A single prime-power block cannot simultaneously kill two nontrivial
components of coprime orders. If both divisibilities become true at that
block, at least one was already true before it. -/
theorem no_simultaneous_death {x y n r j : ℕ} (hxy : x.Coprime y)
    (hr : r.Prime) (hx : x ∣ n*r^j) (hy : y ∣ n*r^j) :
    x ∣ n ∨ y ∣ n := by
  by_cases h : r ∣ x
  · have hn : ¬r ∣ y := by
      intro hd
      exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hxy h hd)
    exact Or.inr ((((hr.coprime_iff_not_dvd.mpr hn).symm).pow_right j).dvd_of_dvd_mul_right hy)
  · exact Or.inl ((((hr.coprime_iff_not_dvd.mpr h).symm).pow_right j).dvd_of_dvd_mul_right hx)

/-- Success in the prime-power stage, including its entry state. -/
def separates (x y current : ℕ) : List ℕ → Prop
  | [] => ¬ (x ∣ current ↔ y ∣ current)
  | k :: ks => (¬ (x ∣ current ↔ y ∣ current)) ∨ separates x y (current*k) ks

/-- If one order divides the final exponent, the stage separates every pair
except a pair already both dead at entry. This holds for every ordering
of the prime-power blocks. -/
theorem covered_stage {x y : ℕ} (cop : x.Coprime y) (ks : List ℕ) (current : ℕ)
    (blocks : ∀ z ∈ ks, ∃ r j : ℕ, r.Prime ∧ z = r^j)
    (cover : x ∣ current*ks.prod) (live : ¬(x ∣ current ∧ y ∣ current)) :
    separates x y current ks := by
  induction ks generalizing current with
  | nil =>
    simp only [List.prod_nil, mul_one] at cover
    exact fun ht => live ⟨cover, ht.mp cover⟩
  | cons k ks ih =>
    by_cases hs : x ∣ current ↔ y ∣ current
    · right
      obtain ⟨r,j,hr,rfl⟩ := blocks k (by simp)
      apply ih (current*r^j) (fun z hz => blocks z (by simp [hz]))
      · simpa [mul_assoc] using cover
      · rintro ⟨hx,hy⟩
        rcases no_simultaneous_death cop hr hx hy with h | h
        · exact live ⟨h,hs.mp h⟩
        · exact live ⟨hs.mpr h,h⟩
    · exact Or.inl hs

open Finset
variable (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H] [IsCyclic G] [IsCyclic H]

/-- In the uniform model with m+1 residual pairs and 2^e on each dyadic
side, at most half of the single samples fail. -/
theorem covered_half (m e : ℕ) (he : 1 ≤ e)
    (hg : Fintype.card G = 2^e) (hh : Fintype.card H = 2^e) :
    2*(Dyadic.misses G H m).card ≤ Fintype.card ((G × H) × Fin (m+1)) := by
  rw [Dyadic.normalized_space_card G H m e hg hh, Dyadic.card_misses]
  have hd := Dyadic.three_mul_ties G H e hg hh
  have hp : 4 ≤ 4^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) he
  have bound := Nat.mul_le_mul_right (4^e) (show 1 ≤ m+1 by omega)
  omega

/-- Count of the complement of the two-miss rectangle in two independent trials. -/
theorem covered_two_trials (m e : ℕ) (he : 1 ≤ e)
    (hg : Fintype.card G = 2^e) (hh : Fintype.card H = 2^e) :
    let W := (G × H) × Fin (m+1)
    let F := Dyadic.misses G H m
    3*Fintype.card (W × W) ≤ 4*(Fintype.card (W × W) - (F ×ˢ F).card) := by
  classical
  dsimp only
  rw [Fintype.card_prod, Finset.card_product]
  have b := covered_half G H m e he hg hh
  have sq := Nat.mul_le_mul b b
  rw [show 2*(Dyadic.misses G H m).card*(2*(Dyadic.misses G H m).card) =
      4*((Dyadic.misses G H m).card*(Dyadic.misses G H m).card) by ring] at sq
  omega

end Antiprime.Budget

/-! ## Headline -/
namespace Antiprime.Headline

/-- A public residual-stage budget covers every width 2^(k+1). -/
theorem power_of_two_width (k : ℕ) {p q mq mp : ℕ} (hpq : q < p)
    (hw : p*q < 2^(2^(k+1))) (hmq : 0 < mq) (hsize : mq ≤ q+1)
    (hq2 : 2 ∣ mq) (hp2 : 2 ∣ mp) :
    let L := 2^(2^k-1)
    mq / mq.gcd mp ≤ L ∧ mq / mq.gcd mp ∣ Budget.coveredLcm L := by
  have h : (2:ℕ)^(k+1) = 2 * 2^k := by rw [pow_succ, Nat.mul_comm]
  rw [h] at hw
  have hp : 0 < (2:ℕ)^k := by positivity
  exact Budget.residual_le_and_dvd hp hpq.le hw hmq hsize hq2 hp2

end Antiprime.Headline
