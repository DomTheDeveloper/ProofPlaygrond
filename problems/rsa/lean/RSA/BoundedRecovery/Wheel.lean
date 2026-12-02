import RSA.BoundedRecovery.Certificates
import RSA.BoundedRecovery.Counting
import RSA.BoundedRecovery.Periodicity

/-!
# Square-residue screening, parity comparison, and bounded midpoint coverage

By Dom the Developer.

The Boolean screen below is the mathematical finite residue-square test.
It is not a proof about a particular Python table encoding or machine time.
All finite examples use ordinary kernel-checked reduction.
-/

namespace RSA.BoundedRecovery

/-- A finite square-residue screen. The integer gap is not truncated at zero. -/
def wheelAllowed (N : Int) (k x : Nat) : Bool :=
  (List.range k).any fun r =>
    decide (((r : Int) * r) % (k : Int) = ((x : Int) * x - N) % (k : Int))

/-- Parity-only Fermat candidates, for an odd target product. -/
def parityAllowed (N : Int) (x : Nat) : Bool :=
  decide ((N % 4 = 1 ∧ (x : Int) % 2 = 1) ∨
    (N % 4 = 3 ∧ (x : Int) % 2 = 0))

theorem wheelAllowed_iff (N : Int) (k x : Nat) :
    wheelAllowed N k x = true ↔
      ∃ r : Nat, r < k ∧
        ((r : Int) * r) % (k : Int) = ((x : Int) * x - N) % (k : Int) := by
  simp [wheelAllowed, List.any_eq_true, List.mem_range]

/-- An exact integer square cannot be removed by any positive-modulus screen. -/
theorem square_passes_wheel (N : Int) (k x : Nat) (y : Int)
    (hk : 0 < k) (hgap : y*y = (x : Int)*x-N) :
    wheelAllowed N k x = true := by
  obtain ⟨r, hr0, hrk, heq⟩ :=
    DifferenceSquares.square_gap_residue_witness N x y k (by omega) hgap
  apply (wheelAllowed_iff N k x).2
  refine ⟨r.toNat, by omega, ?_⟩
  have hr : (r.toNat : Int) = r := by omega
  simpa only [hr] using heq

/-- Every modulus-128 candidate obeys the forced Fermat parity. -/
theorem wheel_implies_parity (N : Int) (x : Nat) (hodd : N % 2 = 1)
    (hit : wheelAllowed N 128 x = true) : parityAllowed N x = true := by
  obtain ⟨r, _, hr⟩ := (wheelAllowed_iff N 128 x).1 hit
  have h4 : ((r : Int)*r)%4 = ((x : Int)*x-N)%4 := by omega
  have hx := DifferenceSquares.square_mod_four (x : Int)
  have hy := DifferenceSquares.square_mod_four (r : Int)
  have hsub := Int.sub_emod ((x : Int)*x) N 4
  have hx0 := Int.emod_nonneg (x : Int) (by decide : (2 : Int) ≠ 0)
  have hx2 := Int.emod_lt_of_pos (x : Int) (by decide : (0 : Int) < 2)
  have hy0 := Int.emod_nonneg (r : Int) (by decide : (2 : Int) ≠ 0)
  have hy2 := Int.emod_lt_of_pos (r : Int) (by decide : (0 : Int) < 2)
  simp only [parityAllowed, decide_eq_true_eq]
  omega

/-- Square-test domination on every common finite interval, including prefixes
ending at the true answer. It is a count theorem, not a machine-time theorem. -/
theorem wheel_count_le_parity (N : Int) (s W : Nat) (hodd : N % 2 = 1) :
    count (wheelAllowed N 128) s W ≤ count (parityAllowed N) s W := by
  apply count_mono
  intro x hit
  exact wheel_implies_parity N x hodd hit

/-- The square screen repeats at its modulus, for every target integer. -/
theorem wheel_periodic (N : Int) (k x : Nat) :
    wheelAllowed N k (x+k) = wheelAllowed N k x := by
  simp [wheelAllowed, Int.sub_emod, Int.mul_emod]

/-- Every odd target has at least one allowed residue modulo 128. -/
theorem wheel_nonempty (N : Int) (hodd : N % 2 = 1) :
    ∃ x : Nat, x < 128 ∧ wheelAllowed N 128 x = true := by
  let X := (N+1)/2
  let Y := (N-1)/2
  have hm : X-Y = 1 := by dsimp [X,Y]; omega
  have hp : X+Y = N := by dsimp [X,Y]; omega
  have gap : Y*Y = X*X-N := by grind
  let x := (X%128).toNat
  let y := (Y%128).toNat
  have hx : (x : Int) = X%128 := by
    have := Int.emod_nonneg X (by decide : (128 : Int) ≠ 0)
    dsimp [x]; omega
  have hy : (y : Int) = Y%128 := by
    have := Int.emod_nonneg Y (by decide : (128 : Int) ≠ 0)
    dsimp [y]; omega
  have xlt : x < 128 := by
    have := Int.emod_lt_of_pos X (by decide : (0 : Int) < 128)
    omega
  have ylt : y < 128 := by
    have := Int.emod_lt_of_pos Y (by decide : (0 : Int) < 128)
    omega
  refine ⟨x, xlt, (wheelAllowed_iff N 128 x).2 ⟨y, ylt, ?_⟩⟩
  rw [hx,hy]
  have hmod := congrArg (fun z : Int => z%128) gap
  simpa [Int.sub_emod, Int.mul_emod] using hmod

/-- Strict count improvement does not hold on every promised input. -/
theorem equal_count_35 :
    count (wheelAllowed 35 128) 6 1 = 1 ∧
    count (parityAllowed 35) 6 1 = 1 := by
  decide

/-- The paper's strict toy example, including every integer midpoint 93–97. -/
theorem strict_count_8509 :
    count (wheelAllowed 8509 128) 93 5 = 2 ∧
    count (parityAllowed 8509) 93 5 = 3 := by
  decide

/-- Direct uniform linear bounds for this concrete wheel. The retained endpoint
is enough to ensure a nonempty periodic filter; no density is assumed. -/
theorem wheel_uniform_count_bounds (N : Int) (s W : Nat) (hW : 0 < W)
    (endpoint : wheelAllowed N 128 (s+(W-1)) = true) :
    W ≤ 256*count (wheelAllowed N 128) s W ∧
      count (wheelAllowed N 128) s W ≤ W := by
  exact count_periodic_128_bounds (wheelAllowed N 128)
    (wheel_periodic N 128) s W hW endpoint

/-- Exact full-period decomposition for the concrete modulus-128 screen. -/
theorem wheel_count_decomposition (N : Int) (s W : Nat) :
    count (wheelAllowed N 128) s W =
      (W/128)*count (wheelAllowed N 128) 0 128 +
        count (wheelAllowed N 128) s (W%128) := by
  exact count_periodic_residue_decomposition (wheelAllowed N 128) 128
    (wheel_periodic N 128) s W

/-- The paper's periodic-density error, with its denominator cleared. -/
theorem wheel_count_density_error (N : Int) (s W : Nat) :
    -(128 : Int)^2 ≤ 128*(count (wheelAllowed N 128) s W : Int) -
        (count (wheelAllowed N 128) 0 128 : Int)*(W : Int) ∧
      128*(count (wheelAllowed N 128) s W : Int) -
        (count (wheelAllowed N 128) 0 128 : Int)*(W : Int) ≤ (128 : Int)^2 := by
  exact count_periodic_residue_error (wheelAllowed N 128) 128 (by decide)
    (wheel_periodic N 128) s W

end RSA.BoundedRecovery
