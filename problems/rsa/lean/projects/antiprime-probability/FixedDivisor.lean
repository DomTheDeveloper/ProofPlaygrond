import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! The largest fixed divisor that can be forced in one of the two signed local
orders at every sufficiently large prime is six. -/
namespace Antiprime.FixedDivisor

/-- Every sufficiently large prime r has a sign for which M divides r±1. -/
def EventuallyDividesSignedOrder (M : ℕ) : Prop :=
  ∃ cut : ℕ, ∀ r : ℕ, cut<r → r.Prime → M ∣ r-1 ∨ M ∣ r+1

private theorem no_interior_unit {M u : ℕ} (hM : M≠0)
    (h : EventuallyDividesSignedOrder M) (hu : u.Coprime M) (lo : 1<u) (hi : u+1<M) :
    False := by
  obtain ⟨cut,hh⟩ := h
  obtain ⟨r,hcut,hr,hru⟩ := Nat.forall_exists_prime_gt_and_modEq cut hM hu
  rcases hh r hcut hr with hd | hd
  · have h1 : 1 ≡ r [MOD M] := (Nat.modEq_iff_dvd' hr.one_le).mpr hd
    have he := (h1.trans hru).eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have zero : u+1 ≡ 0 [MOD M] := (hru.symm.add_right 1).trans hd.modEq_zero_nat
    have he := zero.eq_of_lt_of_lt hi (by omega)
    omega

/-- Dirichlet's theorem realizes every unit as the class of a large prime.
For all other moduli an explicit interior unit witnesses impossibility. -/
theorem classify {M : ℕ} (hM : 0<M) :
    EventuallyDividesSignedOrder M ↔ M=1 ∨ M=2 ∨ M=3 ∨ M=4 ∨ M=6 := by
  constructor
  · intro h
    by_contra! hex
    by_cases oddM : M%2=1
    · have gcd : Nat.Coprime 2 M := Nat.coprime_two_left.mpr ⟨M/2,by omega⟩
      exact no_interior_unit hM.ne' h gcd (by decide) (by omega)
    · let u := 2*(M/4)-1
      have ulo : 1<u := by dsimp [u]; omega
      have uhi : u+1<M := by dsimp [u]; omega
      have oddU : Odd u := ⟨M/4-1,by dsimp [u]; omega⟩
      have gcd : u.Coprime M := by
        by_cases h4 : M%4=0
        · have eq : M=2+2*u := by dsimp [u]; omega
          rw [eq,Nat.coprime_add_mul_right_right]
          exact oddU.coprime_two_right
        · have eq : M=4+2*u := by dsimp [u]; omega
          rw [eq,Nat.coprime_add_mul_right_right]
          exact (Nat.coprime_pow_right_iff (by decide : 0<2) u 2).mpr oddU.coprime_two_right
      exact no_interior_unit hM.ne' h gcd ulo uhi
  · rintro h
    refine ⟨3,fun r hgt hr => ?_⟩
    have h2 : ¬2 ∣ r := fun d => (Nat.ne_of_lt (by omega : 2<r))
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp d)
    have h3 : ¬3 ∣ r := fun d => (Nat.ne_of_lt hgt)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp d)
    let k := r / 12
    let i := r % 12
    have hi : i<12 := Nat.mod_lt _ (by decide)
    have eq : r = 12*k+i := by dsimp [i,k]; omega
    clear_value k i
    subst r
    interval_cases i <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem six_is_largest : EventuallyDividesSignedOrder 6 ∧
    ∀ M : ℕ, 0<M → EventuallyDividesSignedOrder M → M≤6 := by
  refine ⟨(classify (by decide : 0<6)).mpr (by decide), ?_⟩
  intro M hM h
  have hh := (classify hM).mp h
  omega

end Antiprime.FixedDivisor
