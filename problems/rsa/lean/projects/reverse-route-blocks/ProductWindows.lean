import Std

/-!
# Exact product certificates and the size of affine-grid windows

Author: Dom the Developer

The narrow-product certificate already appears in the known-N research.
This standalone integer proof connects it to the new grid-width obstruction:
when both lower factors are at least one grid step, a window narrower than
its squared step cannot aggregate two columns or two rows of a full grid box.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReverseRoutes.CompressedCount

/-- An interval of width below a positive modulus contains at most one
representative of any residue class, including for signed integers. -/
theorem narrow_interval_unique (a b L U M : Int) (_hM : 0 < M)
    (haL : L ≤ a) (haU : a ≤ U) (hbL : L ≤ b) (hbU : b ≤ U)
    (hwidth : U-L < M) (hres : a%M = b%M) : a = b := by
  by_cases hab : a ≤ b
  · have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hres.symm
    have hsmall : (b-a)%M = b-a := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsmall] at hz
    omega
  · have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hres
    have hsmall : (a-b)%M = a-b := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsmall] at hz
    omega

/-- A modular-compatible candidate in a narrow positive product box is exact.
The box and its bounds are supplied hypotheses, not outputs of this theorem. -/
theorem product_box_forces_exact (N P Q Pl Pu Ql Qu K : Int)
    (hK : 0 < K) (hPl : 0 ≤ Pl) (hQl : 0 ≤ Ql)
    (hPlo : Pl ≤ P) (hPhi : P ≤ Pu) (hQlo : Ql ≤ Q) (hQhi : Q ≤ Qu)
    (hNlo : Pl*Ql ≤ N) (hNhi : N ≤ Pu*Qu)
    (hwidth : Pu*Qu-Pl*Ql < K) (hres : (P*Q)%K = N%K) : P*Q = N := by
  apply narrow_interval_unique (P*Q) N (Pl*Ql) (Pu*Qu) K hK
  · exact Int.mul_le_mul hPlo hQlo hQl (by omega)
  · exact Int.mul_le_mul hPhi hQhi (by omega) (by omega)
  · exact hNlo
  · exact hNhi
  · exact hwidth
  · exact hres

/-- The exact product diameter of a rectangle on a grid of step M. -/
theorem grid_product_diameter (M P0 Q0 du dv : Int) :
    (P0+M*du)*(Q0+M*dv)-P0*Q0 =
      M*Q0*du + M*P0*dv + M*M*du*dv := by
  grind

/-- If both lower coordinates are at least the grid step, a narrow
product window cannot contain more than one first-coordinate grid position. -/
theorem thin_grid_window_left (M P0 Q0 du dv : Int)
    (hM : 0 < M) (hP : M ≤ P0) (hQ : M ≤ Q0)
    (hu : 0 ≤ du) (hv : 0 ≤ dv)
    (hwidth : (P0+M*du)*(Q0+M*dv)-P0*Q0 < M*M) : du = 0 := by
  by_cases hz : du = 0
  · exact hz
  have hu1 : 1 ≤ du := by omega
  have hMdu : M ≤ M*du := by
    have h := Int.mul_le_mul_of_nonneg_left hu1 (Int.le_of_lt hM)
    simpa using h
  have hMdv : 0 ≤ M*dv := Int.mul_nonneg (Int.le_of_lt hM) hv
  have hmul : (P0+M)*Q0 ≤ (P0+M*du)*(Q0+M*dv) := by
    apply Int.mul_le_mul
    · omega
    · omega
    · omega
    · omega
  have hMQ : M*M ≤ M*Q0 := Int.mul_le_mul_of_nonneg_left hQ (Int.le_of_lt hM)
  have he : (P0+M)*Q0 = P0*Q0+M*Q0 := by grind
  rw [he] at hmul
  omega

/-- The symmetric restriction for the second grid coordinate. -/
theorem thin_grid_window_right (M P0 Q0 du dv : Int)
    (hM : 0 < M) (hP : M ≤ P0) (hQ : M ≤ Q0)
    (hu : 0 ≤ du) (hv : 0 ≤ dv)
    (hwidth : (P0+M*du)*(Q0+M*dv)-P0*Q0 < M*M) : dv = 0 := by
  apply thin_grid_window_left M Q0 P0 dv du hM hQ hP hv hu
  simpa only [Int.mul_comm] using hwidth

/-- Such strict product windows isolate a single full-grid cell. This is a
restriction on this box certificate, not on all implicit representations. -/
theorem thin_grid_window_singleton (M P0 Q0 du dv : Int)
    (hM : 0 < M) (hP : M ≤ P0) (hQ : M ≤ Q0)
    (hu : 0 ≤ du) (hv : 0 ≤ dv)
    (hwidth : (P0+M*du)*(Q0+M*dv)-P0*Q0 < M*M) : du = 0 ∧ dv = 0 := by
  exact ⟨thin_grid_window_left M P0 Q0 du dv hM hP hQ hu hv hwidth,
    thin_grid_window_right M P0 Q0 du dv hM hP hQ hu hv hwidth⟩

/-- In count-of-grid-points notation, both side lengths must be one. -/
theorem thin_grid_rectangle_unit_width (M P0 Q0 : Int) (n k : Nat)
    (hM : 0 < M) (hP : M ≤ P0) (hQ : M ≤ Q0) (hn : 0 < n) (hk : 0 < k)
    (hwidth : (P0+M*((n:Int)-1))*(Q0+M*((k:Int)-1))-P0*Q0 < M*M) :
    n = 1 ∧ k = 1 := by
  have h := thin_grid_window_singleton M P0 Q0 ((n:Int)-1) ((k:Int)-1)
    hM hP hQ (by omega) (by omega) hwidth
  omega

end ReverseRoutes.CompressedCount
