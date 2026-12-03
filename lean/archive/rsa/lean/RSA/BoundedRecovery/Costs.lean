import RSA.BoundedRecovery.Boxes
import RSA.BoundedRecovery.Affine

/-!
# Conservative arithmetic charges and bit-width bounds

By Dom the Developer.

These are exact natural-number bounds in a DECLARED ARITHMETIC MODEL.
The charge is L³ per prefix/query and L² per ordinary product/square test.
One initialization is charged per prefix, with its inverse reused by the
intended traversal. The simple executable Lean reference may recompute that
inverse; no operational cost correspondence is proved for either Lean or
CPython. This module does not certify hardware timings or a faster general
factoring algorithm. The Big-O predicate below is explicitly defined as
eventual constant-factor domination of natural-valued model functions.
-/

namespace RSA.BoundedRecovery.Costs

def bitLength (N : Nat) : Nat := if N = 0 then 0 else N.log2+1
def factorWidth (L : Nat) : Nat := (L+1)/2
def blockWidth (L : Nat) : Nat := (factorWidth L+1)/2
def blockSize (L : Nat) : Nat := 2^blockWidth L

/-- Equal positive factor widths determine the common width from the product. -/
theorem equal_factor_width_from_product (n p q : Nat) (hn : 0 < n)
    (plo : 2^(n-1) ≤ p) (phi : p < 2^n)
    (qlo : 2^(n-1) ≤ q) (qhi : q < 2^n) :
    factorWidth (bitLength (p*q)) = n := by
  have powerpos : 0 < 2^(n-1) := Nat.two_pow_pos _
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have nonzero : p*q ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp hq)
  have lower : 2^(2*(n-1)) ≤ p*q := by
    rw [show 2*(n-1) = (n-1)+(n-1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul plo qlo
  have upper : p*q < 2^(2*n) := by
    rw [show 2*n = n+n by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt phi qhi
  have loglo := (Nat.le_log2 nonzero).mpr lower
  have loghi := (Nat.log2_lt nonzero).mpr upper
  simp only [factorWidth, bitLength, ite_eq_right nonzero]
  omega

/-- The block modulus used by the coverage theorem is computable from N alone. -/
theorem public_blockSize_from_product (N n p q : Nat) (hn : 0 < n)
    (plo : 2^(n-1) ≤ p) (phi : p < 2^n)
    (qlo : 2^(n-1) ≤ q) (qhi : q < 2^n) (product : p*q = N) :
    blockSize (bitLength N) = 2^((n+1)/2) := by
  have width : factorWidth (bitLength N) = n := by
    rw [← product]
    exact equal_factor_width_from_product n p q hn plo phi qlo qhi
  simp only [blockSize, blockWidth, width]

/-- Nested ceiling halves equal the integer ceiling quarter. -/
theorem blockWidth_eq (L : Nat) : blockWidth L = (L+3)/4 := by
  simp only [blockWidth, factorWidth]
  omega

theorem blockWidth_le (L : Nat) (hL : 0 < L) : blockWidth L ≤ L := by
  rw [blockWidth_eq]
  omega

theorem blockSize_pos (L : Nat) : 0 < blockSize L := Nat.two_pow_pos _

/-- A full factor fits below the square of the block modulus. -/
theorem factor_power_le_block_square (L : Nat) :
    2^factorWidth L ≤ (blockSize L)^2 := by
  have exponents : factorWidth L ≤ blockWidth L*2 := by
    simp only [blockWidth]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) exponents
  simpa [blockSize, Nat.pow_mul] using h

/-- Ceiling-quarter rounding loses at most a factor of two. -/
theorem blockSize_bound (L : Nat) : blockSize L ≤ 2*2^(L/4) := by
  have exponents : blockWidth L ≤ L/4+1 := by
    rw [blockWidth_eq]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) exponents
  simpa [blockSize, Nat.pow_succ, Nat.mul_comm] using h

/-- Squared block sizes lose at most a factor of four at the half-bit exponent. -/
theorem blockSize_square_bound (L : Nat) : (blockSize L)^2 ≤ 4*2^(L/2) := by
  have exponents : blockWidth L*2 ≤ L/2+2 := by
    rw [blockWidth_eq]
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) exponents
  change (2^blockWidth L)^2 ≤ 4*2^(L/2)
  calc
    _ = 2^(blockWidth L*2) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(L/2+2) := h
    _ = 4*2^(L/2) := by rw [Nat.pow_add]; simp [Nat.mul_comm]

def affineCharge (L M : Nat) : Nat := (M/2)*L^3+((M/2)*M)*L^2
def affineEnvelope (L : Nat) : Nat := 2^(L/4)*L^3+2^(L/2)*L^2

/-- Actual finite prefix/row counts transfer to the declared affine charge. -/
theorem affine_counts_transfer (L M prefixes rows : Nat)
    (hp : prefixes ≤ M/2) (hr : rows ≤ (M/2)*M) :
    prefixes*L^3+rows*L^2 ≤ affineCharge L M := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hr)

/-- Explicit constant in the paper's affine arithmetic-model envelope. -/
theorem affine_charge_bound (L : Nat) :
    affineCharge L (blockSize L) ≤ 4*affineEnvelope L := by
  have hsize := blockSize_bound L
  have hhalf : blockSize L/2 ≤ 2^(L/4) := by omega
  have hsquare := blockSize_square_bound L
  have half_le := Nat.div_le_self (blockSize L) 2
  have hrows := Nat.mul_le_mul_right (blockSize L) half_le
  have rowbudget : (blockSize L/2)*blockSize L ≤ 4*2^(L/2) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsquare
    omega
  have prefixcharge := Nat.mul_le_mul_right (L^3) hhalf
  have rowcharge := Nat.mul_le_mul_right (L^2) rowbudget
  simp only [affineCharge, affineEnvelope]
  grind

/-- The complete formal candidate list obeys the same arithmetic-model bound. -/
theorem affine_candidate_charge_bound (N : Int) (L : Nat) :
    (blockSize L/2)*L^3 + (Affine.candidates N (blockSize L)).length*L^2 ≤
      4*affineEnvelope L := by
  rw [Affine.candidates_length]
  exact affine_charge_bound L

/-- Input-bit-length specialization for the actual finite candidate specification. -/
theorem affine_input_charge_bound (N : Nat) :
    let L := bitLength N
    (blockSize L/2)*L^3 + (Affine.candidates (N : Int) (blockSize L)).length*L^2 ≤
      4*affineEnvelope L := affine_candidate_charge_bound N (bitLength N)

def boxCharge (L M m : Nat) : Nat := (M/2)*(2+(2*m+1)*M)*L^3
def boxEnvelope (L : Nat) : Nat := 2^(L/2)*L^4

/-- The per-prefix query budget has an explicit linear-width envelope. -/
theorem box_prefix_linear_bound (L M m : Nat)
    (hL : 0 < L) (hM : 0 < M) (hm : m ≤ L) :
    2+(2*m+1)*M ≤ 5*L*M := by
  have levels := Nat.mul_le_mul_right M hm
  have width := Nat.mul_le_mul_right M (show 1 ≤ L by omega)
  simp only [Nat.one_mul] at width
  grind

/-- One valid disjoint rectangle tree receives the proved count/witness charge. -/
theorem box_tree_charge (L M m : Nat) (tree : Boxes.Tree m m)
    (valid : tree.Valid) (points : tree.weight ≤ M) :
    (1+tree.visits+tree.witnesses)*L^3 ≤ (2+(2*m+1)*M)*L^3 := by
  exact Nat.mul_le_mul_right _ (Boxes.prefix_budget tree valid points)

/-- Sum the actual count/witness charges of a finite family of prefix trees. -/
def boxForestCharge (L : Nat) : List (Boxes.Tree m m) → Nat
  | [] => 0
  | tree :: rest => (1+tree.visits+tree.witnesses)*L^3 + boxForestCharge L rest

theorem box_forest_budget (L M m : Nat) (trees : List (Boxes.Tree m m))
    (valid : ∀ tree ∈ trees, tree.Valid)
    (points : ∀ tree ∈ trees, tree.weight ≤ M) :
    boxForestCharge L trees ≤ trees.length*((2+(2*m+1)*M)*L^3) := by
  induction trees with
  | nil => simp [boxForestCharge]
  | cons tree rest ih =>
      have head := box_tree_charge L M m tree (valid tree (by simp)) (points tree (by simp))
      have tail := ih (by intro t ht; exact valid t (by simp [ht]))
        (by intro t ht; exact points t (by simp [ht]))
      simp only [boxForestCharge, List.length_cons]
      grind

/-- The proved tree budgets transfer to the full prefix-family model charge. -/
theorem box_forest_transfer (L M m : Nat) (trees : List (Boxes.Tree m m))
    (valid : ∀ tree ∈ trees, tree.Valid)
    (points : ∀ tree ∈ trees, tree.weight ≤ M)
    (prefixes : trees.length ≤ M/2) :
    boxForestCharge L trees ≤ boxCharge L M m := by
  have h := box_forest_budget L M m trees valid points
  have mul := Nat.mul_le_mul_right ((2+(2*m+1)*M)*L^3) prefixes
  simp only [boxCharge]
  grind

/-- Explicit constant in the predecessor's arithmetic-model envelope. -/
theorem box_charge_bound (L : Nat) (hL : 0 < L) :
    boxCharge L (blockSize L) (blockWidth L) ≤ 20*boxEnvelope L := by
  have per := box_prefix_linear_bound L (blockSize L) (blockWidth L)
    hL (blockSize_pos L) (blockWidth_le L hL)
  have prefixes := Nat.div_le_self (blockSize L) 2
  have combined := Nat.mul_le_mul prefixes per
  have charged := Nat.mul_le_mul_right (L^3) combined
  have square := blockSize_square_bound L
  have scaled := Nat.mul_le_mul_right (5*L^4) square
  simp only [boxCharge, boxEnvelope]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at charged scaled ⊢
  grind

/-- Eventual constant-factor domination of natural-valued model charges. -/
def IsBigO (f g : Nat → Nat) : Prop :=
  ∃ C threshold : Nat, 0 < C ∧ ∀ n, threshold ≤ n → f n ≤ C*g n

theorem affine_model_isBigO :
    IsBigO (fun L => affineCharge L (blockSize L)) affineEnvelope := by
  exact ⟨4, 0, by decide, fun L _ => affine_charge_bound L⟩

theorem box_model_isBigO :
    IsBigO (fun L => boxCharge L (blockSize L) (blockWidth L)) boxEnvelope := by
  exact ⟨20, 1, by decide, fun L hL => box_charge_bound L (by omega)⟩

def wheelCharge (L setup tests : Nat) : Nat := setup+tests*L^2

/-- A square-test count bound transfers to the declared wheel arithmetic charge. -/
theorem wheel_charge_bound (L setup tests W : Nat) (bound : tests ≤ W) :
    wheelCharge L setup tests ≤ setup+W*L^2 := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) setup

/-- Two upper envelopes alone do not imply an ordering of the underlying costs. -/
theorem upper_bounds_do_not_imply_dominance :
    IsBigO (fun _ => 2) (fun n => n^2) ∧
      IsBigO (fun _ => 1) (fun n => n^4) ∧
      ¬ ∃ threshold : Nat, ∀ n, threshold ≤ n → (2 : Nat) ≤ 1 := by
  constructor
  · refine ⟨2, 1, by decide, ?_⟩
    intro n hn
    change 2 ≤ 2*n^2
    have pos : 0 < n^2 := Nat.pow_pos (by omega)
    omega
  · constructor
    · refine ⟨1, 1, by decide, ?_⟩
      intro n hn
      change 1 ≤ 1*n^4
      have pos : 0 < n^4 := Nat.pow_pos (by omega)
      omega
    · rintro ⟨threshold, h⟩
      have impossible := h threshold (Nat.le_refl _)
      omega

/-- Arithmetic facts about the largest recorded tuple, not a proof of its provenance. -/
theorem recorded_largest_arithmetic :
    64817*63781 = (4134093077 : Nat) ∧ bitLength 4134093077 = 32 ∧
      bitLength 64817 = 16 ∧ bitLength 63781 = 16 ∧
      (4134093077 : Nat) < 2^32 := by decide

end RSA.BoundedRecovery.Costs
