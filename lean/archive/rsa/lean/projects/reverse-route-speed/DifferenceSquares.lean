import Std

/-!
# Exact sum/difference certificates for bounded recovery experiments

By Dom the Developer.

Theorems about integer arithmetic only. They establish candidate correctness,
odd-factor midpoint coverage, and safe parity/increment rules. They do not
assert an efficient global search, primality, or a machine-time bound.
-/

namespace ReverseRoutes.DifferenceSquares

/-- Expanding a sum/difference pair gives the difference of two squares. -/
theorem sum_difference_product (x y : Int) :
    (x-y)*(x+y)=x*x-y*y := by
  grind

/-- A square gap certifies an ordinary integer product. -/
theorem square_gap_product (N x y : Int) (hgap : y*y=x*x-N) :
    (x-y)*(x+y)=N := by
  rw [sum_difference_product]
  omega

/-- Explicit lower bounds make the certified factors ordered and nontrivial. -/
theorem nontrivial_factor_certificate (N x y : Int)
    (hy : 0 ≤ y) (hsmall : 2 ≤ x-y) (hgap : y*y=x*x-N) :
    2 ≤ x-y ∧ x-y ≤ x+y ∧ (x-y)*(x+y)=N := by
  exact ⟨hsmall, by omega, square_gap_product N x y hgap⟩

/-- Equal-parity coordinates are recovered exactly by integer halving. -/
theorem odd_midpoint_coordinates (p q : Int)
    (hp : p%2=1) (hq : q%2=1) :
    (p+q)/2-(p-q)/2=q ∧ (p+q)/2+(p-q)/2=p := by
  omega

/-- Every ordered odd factor pair occurs at its integer midpoint and half-gap. -/
theorem odd_factor_midpoint_certificate (N p q : Int)
    (hp : p%2=1) (hq : q%2=1) (hlo : 2 ≤ q) (horder : q ≤ p)
    (hprod : p*q=N) :
    let x := (p+q)/2
    let y := (p-q)/2
    0 ≤ y ∧ 2 ≤ x-y ∧ x-y=q ∧ x+y=p ∧ y*y=x*x-N := by
  dsimp
  have hc := odd_midpoint_coordinates p q hp hq
  have hi := sum_difference_product ((p+q)/2) ((p-q)/2)
  have hpq : q*p=N := by grind
  rw [hc.1, hc.2, hpq] at hi
  exact ⟨by omega, by omega, hc.1, hc.2, by omega⟩

/-- The midpoint displacement has this exact difference-of-squares identity. -/
theorem midpoint_distance_identity (N x y s : Int)
    (hgap : y*y=x*x-N) :
    (x-s)*(x+s)=y*y-(s*s-N) := by
  rw [sum_difference_product]
  omega

/-- The candidate gap can be updated without recomputing its square. -/
theorem square_gap_increment (N x d : Int) :
    (x+d)*(x+d)-N=(x*x-N)+2*x*d+d*d := by
  grind

/-- Consecutive Fermat candidates change the gap by the next odd integer. -/
theorem square_gap_step_one (N x : Int) :
    (x+1)*(x+1)-N=(x*x-N)+2*x+1 := by
  grind

/-- A parity-restricted Fermat loop can update the gap in steps of two. -/
theorem square_gap_step_two (N x : Int) :
    (x+2)*(x+2)-N=(x*x-N)+4*x+4 := by
  grind

/-- An integer square modulo four is its argument's parity bit. -/
theorem square_mod_four (x : Int) : (x*x)%4=x%2 := by
  have h0 := Int.emod_nonneg x (by decide : (4:Int) ≠ 0)
  have h4 := Int.emod_lt_of_pos x (by decide : (0:Int)<4)
  have hc : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases hc with h | h | h | h
  · have h2 : x%2=0 := by omega
    simp [Int.mul_emod, h, h2]
  · have h2 : x%2=1 := by omega
    simp [Int.mul_emod, h, h2]
  · have h2 : x%2=0 := by omega
    simp [Int.mul_emod, h, h2]
  · have h2 : x%2=1 := by omega
    simp [Int.mul_emod, h, h2]

/-- For odd N, its residue modulo four fixes the midpoint's allowed parity. -/
theorem odd_product_parity_filter (N x y : Int)
    (hodd : N%2=1) (hgap : y*y=x*x-N) :
    (N%4=1 ∧ x%2=1 ∧ y%2=0) ∨
    (N%4=3 ∧ x%2=0 ∧ y%2=1) := by
  have hprod : x*x-y*y=N := by omega
  have hmod : (x%2-y%2)%4=N%4 := by
    rw [← square_mod_four x, ← square_mod_four y, ← Int.sub_emod, hprod]
  have hx0 := Int.emod_nonneg x (by decide : (2:Int) ≠ 0)
  have hx2 := Int.emod_lt_of_pos x (by decide : (0:Int)<2)
  have hy0 := Int.emod_nonneg y (by decide : (2:Int) ≠ 0)
  have hy2 := Int.emod_lt_of_pos y (by decide : (0:Int)<2)
  omega

/-- Rounding a lower bound to the next odd integer cannot pass an odd witness. -/
theorem odd_ceiling_le (lower q : Int) (hlo : lower ≤ q) (hq : q%2=1) :
    lower+(1-lower%2) ≤ q := by
  omega

/-- A lower bound on the smaller factor gives a safe inclusive midpoint stop. -/
theorem midpoint_stop_bound (N p q qlo : Int)
    (hpos : 0 < qlo) (hlo : qlo ≤ q) (horder : q ≤ p)
    (hprod : p*q=N) :
    (p+q)/2 ≤ (N/qlo+qlo)/2 := by
  have hp0 : 0 ≤ p-qlo := by omega
  have hq0 : 0 ≤ q-qlo := by omega
  have hmul := Int.mul_nonneg hp0 hq0
  have hbound : (p+q-qlo)*qlo ≤ N := by grind
  have hdiv := (Int.le_ediv_iff_mul_le hpos).mpr hbound
  omega

/-- Every exact square gap passes a finite residue-square test at any positive modulus. -/
theorem square_gap_residue_witness (N x y K : Int)
    (hK : 0 < K) (hgap : y*y=x*x-N) :
    ∃ r : Int, 0 ≤ r ∧ r < K ∧ (r*r)%K=(x*x-N)%K := by
  refine ⟨y%K, Int.emod_nonneg y (Int.ne_of_gt hK),
    Int.emod_lt_of_pos y hK, ?_⟩
  rw [← hgap]
  exact (Int.mul_emod y y K).symm

/-- Excluding every residue square excludes an integer square at this midpoint. -/
theorem residue_filter_excludes_square (N x K : Int) (hK : 0 < K)
    (hfilter : ∀ r : Int, 0 ≤ r → r < K → (r*r)%K ≠ (x*x-N)%K) :
    ∀ y : Int, y*y ≠ x*x-N := by
  intro y hgap
  obtain ⟨r, hr0, hrK, heq⟩ := square_gap_residue_witness N x y K hK hgap
  exact hfilter r hr0 hrK heq

end ReverseRoutes.DifferenceSquares
