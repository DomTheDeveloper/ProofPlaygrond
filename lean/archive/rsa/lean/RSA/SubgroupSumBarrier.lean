import Std

/-!
# Subgroup-sum structure of the crossing-strip period value

This file formalizes the elementary ARITHMETIC IDENTITY underlying section 5 / Appendix A of
the `floor-sum-barrier` paper:

  S_d(ℓ) := Σ_{i=0}^{ℓ-1} (i^d mod ℓ) = gcd(d, ℓ-1) · (sum of the index-gcd(d,ℓ-1) multiplicative
  subgroup of F_ℓ^*).

General statement (proof: Appendix A of the paper; elementary, via the fiber count of the power
map x ↦ x^d on the cyclic group F_ℓ^*, which is gcd(d,ℓ-1)-to-1 onto the subgroup {x^d}):

    ∀ prime ℓ, ∀ d ≥ 1,  powerSum d ℓ = Nat.gcd d (ℓ-1) * subgroupSum ℓ (Nat.gcd d (ℓ-1)).

We machine-check this identity on finite instances with `decide` (pure kernel, axiom-free), and
the degree-2 specialization to Dirichlet's class number (h(-ℓ) supplied as a cited literal, exactly
as `ClassNumberMoments.lean` cites the analytic trace formulas).

SCOPE / HONEST CAVEAT. This certifies only the elementary IDENTITY. It does NOT, and cannot,
certify the "barrier": that no finite-degree representation yields a sub-√ crossing counter is an
inference from the best known complexity of these subgroup sums, and a proof of it would settle
the deterministic hardness of factoring, which is open. No hardness claim is formalized here.
-/
namespace RSA.SubgroupSumBarrier

/-- `S_d(ℓ) = Σ_{i=0}^{ℓ-1} (i^d mod ℓ)`. -/
def powerSum (d ℓ : Nat) : Nat :=
  ((List.range ℓ).map (fun i => (i ^ d) % ℓ)).foldl (· + ·) 0

/-- Distinct elements of a `Nat` list, order-independent sum helper. -/
def distinctVals : List Nat → List Nat
  | [] => []
  | x :: xs => let r := distinctVals xs; if r.contains x then r else x :: r

/-- Sum of the distinct values `{ x^g mod ℓ : 1 ≤ x < ℓ }`, i.e. the order-`(ℓ-1)/g`
multiplicative subgroup `{x^g}` of `F_ℓ^*` (which equals the image `{x^d}` when `g = gcd(d,ℓ-1)`). -/
def subgroupSum (ℓ g : Nat) : Nat :=
  (distinctVals (((List.range ℓ).drop 1).map (fun x => (x ^ g) % ℓ))).foldl (· + ·) 0

/-! ## The structure identity on finite instances
`powerSum d ℓ = gcd(d, ℓ-1) · subgroupSum ℓ (gcd(d, ℓ-1))`. -/

theorem structure_d2_l11 :
    powerSum 2 11 = Nat.gcd 2 10 * subgroupSum 11 (Nat.gcd 2 10) := by decide

theorem structure_d2_l23 :
    powerSum 2 23 = Nat.gcd 2 22 * subgroupSum 23 (Nat.gcd 2 22) := by decide

theorem structure_d3_l7 :
    powerSum 3 7 = Nat.gcd 3 6 * subgroupSum 7 (Nat.gcd 3 6) := by decide

theorem structure_d3_l13 :
    powerSum 3 13 = Nat.gcd 3 12 * subgroupSum 13 (Nat.gcd 3 12) := by decide

theorem structure_d4_l17 :
    powerSum 4 17 = Nat.gcd 4 16 * subgroupSum 17 (Nat.gcd 4 16) := by decide

theorem structure_d5_l11 :
    powerSum 5 11 = Nat.gcd 5 10 * subgroupSum 11 (Nat.gcd 5 10) := by decide

/-! ## Degree-2 specialization to the class number
`S_2(ℓ) = ℓ(ℓ-1)/2 - ℓ·h(-ℓ)` for `ℓ ≡ 3 (mod 4)`; the class number `h(-ℓ)` is cited (a
literal here), exactly as the analytic trace formulas are cited in `ClassNumberMoments.lean`. -/

/-- `h(-11) = 1`. -/
theorem classNumber_l11 : powerSum 2 11 = 11 * (11 - 1) / 2 - 11 * 1 := by decide

/-- `h(-23) = 3`. -/
theorem classNumber_l23 : powerSum 2 23 = 23 * (23 - 1) / 2 - 23 * 3 := by decide

/-- `h(-83) = 3` (larger instance; still plain `decide`, axiom-free). -/
theorem classNumber_l83 : powerSum 2 83 = 83 * (83 - 1) / 2 - 83 * 3 := by decide

/-! ## Degree does not escape: the cubic/quartic instances are nontrivial subgroup sums
(i.e. `gcd(d, ℓ-1) > 1`, so the value is a proper power-residue sum, not the trivial bijection). -/

theorem nontrivial_d3_l13 : Nat.gcd 3 12 = 3 := by decide
theorem nontrivial_d4_l17 : Nat.gcd 4 16 = 4 := by decide

end RSA.SubgroupSumBarrier
