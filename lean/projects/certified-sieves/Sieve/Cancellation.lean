import Std

/-!
# Exact floor-difference cancellation

All divisions in this module are Int Euclidean divisions, so with D > 0 they
are mathematical floors even when P is negative. The identities apply to
arbitrary integer-valued data; no polynomial, reflection, or complete-period
hypothesis is needed for the identities themselves. Enumeration-free evaluation
of the resulting root counts is a separate algorithmic problem.
-/

namespace CertifiedSieve.Cancellation

def floorDiff (P E D : Int) : Int := (P + E) / D - P / D

def carry (P E D : Int) : Int := if D ≤ P % D + E then 1 else 0

theorem arbitrary_offset_decomposition (P E D : Int) (hD : 0 < D) :
    floorDiff P E D = E / D + carry P (E % D) D := by
  unfold floorDiff carry
  rw [Int.add_ediv_of_pos hD]
  omega

theorem small_offset_cancellation (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = carry P E D := by
  rw [arbitrary_offset_decomposition P E D hD,
    Int.ediv_eq_zero_of_lt hE hED, Int.emod_eq_of_lt hE hED]
  omega

theorem small_offset_zero_or_one (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 0 ∨ floorDiff P E D = 1 := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp

theorem small_offset_eq_one_iff (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 1 ↔ D ≤ P % D + E := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp_all

theorem small_offset_eq_zero_iff (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 0 ↔ P % D + E < D := by
  rw [small_offset_cancellation P E D hD hE hED]
  unfold carry
  split <;> simp_all <;> omega

theorem short_root_iff (P D j : Int) (hD : 0 < D)
    (hj : 1 ≤ j) (hjD : j < D) :
    (P + j) % D = 0 ↔ P % D + j = D := by
  have hr0 : 0 ≤ P % D := Int.emod_nonneg P (by omega)
  have hrD : P % D < D := Int.emod_lt_of_pos P hD
  rw [← Int.emod_add_emod P D j]
  constructor
  · intro hz
    by_cases hsmall : P % D + j < D
    · rw [Int.emod_eq_of_lt (by omega) hsmall] at hz
      omega
    · have hs : 0 ≤ P % D + j - D := by omega
      have ht : P % D + j - D < D := by omega
      have heq := Int.emod_eq_of_lt hs ht
      rw [Int.emod_sub_cancel] at heq
      omega
  · intro h
    rw [h]
    simp

theorem carry_iff_root_offset (P E D : Int)
    (hD : 0 < D) (_hE : 0 ≤ E) (hED : E < D) :
    D ≤ P % D + E ↔ ∃ j : Int, 1 ≤ j ∧ j ≤ E ∧ (P + j) % D = 0 := by
  have hr0 : 0 ≤ P % D := Int.emod_nonneg P (by omega)
  have hrD : P % D < D := Int.emod_lt_of_pos P hD
  constructor
  · intro hc
    refine ⟨D - P % D, by omega, by omega, ?_⟩
    apply (short_root_iff P D (D - P % D) hD (by omega) (by omega)).mpr
    omega
  · rintro ⟨j, hj, hjE, hroot⟩
    have h := (short_root_iff P D j hD hj (by omega)).mp hroot
    omega

theorem small_offset_root_characterization (P E D : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    floorDiff P E D = 1 ↔
      ∃ j : Int, 1 ≤ j ∧ j ≤ E ∧ (P + j) % D = 0 := by
  rw [small_offset_eq_one_iff P E D hD hE hED]
  exact carry_iff_root_offset P E D hD hE hED

theorem short_root_unique (P E D j k : Int)
    (hD : 0 < D) (hED : E < D)
    (hj : 1 ≤ j) (hjE : j ≤ E) (hk : 1 ≤ k) (hkE : k ≤ E)
    (hrj : (P + j) % D = 0) (hrk : (P + k) % D = 0) : j = k := by
  have h1 := (short_root_iff P D j hD hj (by omega)).mp hrj
  have h2 := (short_root_iff P D k hD hk (by omega)).mp hrk
  omega

theorem root_offset_is_explicit (P E D j : Int)
    (hD : 0 < D) (hED : E < D) (hj : 1 ≤ j) (hjE : j ≤ E)
    (hrj : (P + j) % D = 0) : j = D - P % D := by
  have h := (short_root_iff P D j hD hj (by omega)).mp hrj
  omega

theorem floorDiff_nonnegative (P E D : Int) (hD : 0 < D) (hE : 0 ≤ E) :
    0 ≤ floorDiff P E D := by
  have h := Int.ediv_le_ediv hD (show P ≤ P + E by omega)
  unfold floorDiff
  omega

theorem floorDiff_monotone_offset (P E F D : Int) (hD : 0 < D) (hEF : E ≤ F) :
    floorDiff P E D ≤ floorDiff P F D := by
  have h := Int.ediv_le_ediv hD (show P + E ≤ P + F by omega)
  unfold floorDiff
  omega

theorem single_step (P D : Int) (hD : 0 < D) :
    floorDiff P 1 D = if (P + 1) % D = 0 then 1 else 0 := by
  by_cases hD1 : D = 1
  · subst D
    simp only [floorDiff, Int.ediv_one, Int.emod_one, if_true]
    omega
  · have h1D : (1 : Int) < D := by omega
    rw [small_offset_cancellation P 1 D hD (by omega) h1D]
    unfold carry
    have hrD := Int.emod_lt_of_pos P hD
    have hc : D ≤ P % D + 1 ↔ (P + 1) % D = 0 := by
      rw [short_root_iff P D 1 hD (by omega) h1D]
      omega
    simp [hc]

/- Finite sums are kept explicit to make the executable semantics independent
   of an external algebra library. sumUpto n f means sum f(1),...,f(n). -/
def zsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + zsum xs f

def sumUpto : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumUpto n f + f (n + 1)

theorem zsum_add {α : Type} (xs : List α) (f g : α → Int) :
    zsum xs (fun x => f x + g x) = zsum xs f + zsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [zsum, ih]; omega

theorem zsum_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) : zsum xs f = zsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [zsum, zsum, h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem zsum_zero {α : Type} (xs : List α) : zsum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [zsum, ih]

theorem sumUpto_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ j, 1 ≤ j → j ≤ n → f j = g j) : sumUpto n f = sumUpto n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumUpto, sumUpto, h (n + 1) (by omega) (by omega)]
    rw [ih (by intro j hj hjn; exact h j hj (by omega))]

theorem sumUpto_cutoff (E B : Nat) (hEB : E ≤ B) (f : Nat → Int)
    (hzero : ∀ j, E < j → f j = 0) : sumUpto B f = sumUpto E f := by
  induction B with
  | zero =>
    have hE : E = 0 := by omega
    subst E
    rfl
  | succ B ih =>
    by_cases heq : E = B + 1
    · rw [heq]
    · have hEB' : E ≤ B := by omega
      rw [sumUpto, hzero (B + 1) (by omega), ih hEB']
      omega

theorem sumUpto_zsum_exchange {α : Type} (xs : List α) (B : Nat)
    (f : α → Nat → Int) :
    zsum xs (fun x => sumUpto B (f x)) =
      sumUpto B (fun j => zsum xs (fun x => f x j)) := by
  induction B with
  | zero => simpa [sumUpto] using zsum_zero xs
  | succ B ih =>
    simp only [sumUpto]
    rw [zsum_add, ih]

/-- Counts every crossed multiple; E is unrestricted and may exceed D. -/
theorem floorDiff_eq_root_sum (P D : Int) (E : Nat) (hD : 0 < D) :
    floorDiff P (E : Int) D =
      sumUpto E (fun j => if (P + (j : Int)) % D = 0 then 1 else 0) := by
  induction E with
  | zero => simp [floorDiff, sumUpto]
  | succ E ih =>
    rw [sumUpto, ← ih]
    have hstep := single_step (P + (E : Int)) D hD
    have hcast : ((E + 1 : Nat) : Int) = (E : Int) + 1 := by omega
    rw [hcast]
    have hadd : P + ((E : Int) + 1) = P + (E : Int) + 1 := by omega
    rw [hadd]
    unfold floorDiff at *
    simp only [Int.add_assoc] at *
    omega

theorem floorDiff_eq_masked_root_sum (P D : Int) (E B : Nat)
    (hD : 0 < D) (hEB : E ≤ B) :
    floorDiff P (E : Int) D =
      sumUpto B (fun j => if j ≤ E ∧ (P + (j : Int)) % D = 0 then 1 else 0) := by
  rw [sumUpto_cutoff E B hEB _ (by intro j hj; simp [show ¬ j ≤ E by omega])]
  rw [floorDiff_eq_root_sum P D E hD]
  apply sumUpto_congr
  intro j hj hjE
  simp [hjE]

/-- Exact nonlinear cancellation with arbitrary numerators and variable offsets.
    The right side groups work by modular roots, with a bound on the offsets. -/
theorem nonlinear_cancellation {α : Type} (xs : List α)
    (P : α → Int) (E : α → Nat) (D : Int) (B : Nat)
    (hD : 0 < D) (hEB : ∀ x, x ∈ xs → E x ≤ B) :
    zsum xs (fun x => floorDiff (P x) (E x : Int) D) =
      sumUpto B (fun j => zsum xs (fun x =>
        if j ≤ E x ∧ (P x + (j : Int)) % D = 0 then 1 else 0)) := by
  calc
    zsum xs (fun x => floorDiff (P x) (E x : Int) D) =
      zsum xs (fun x => sumUpto B (fun j =>
        if j ≤ E x ∧ (P x + (j : Int)) % D = 0 then 1 else 0)) := by
          apply zsum_congr
          intro x hx
          exact floorDiff_eq_masked_root_sum (P x) D (E x) B hD (hEB x hx)
    _ = _ := sumUpto_zsum_exchange xs B _

theorem small_offsets_sum_cancellation {α : Type} (xs : List α)
    (P E : α → Int) (D : Int) (hD : 0 < D)
    (hE : ∀ x, x ∈ xs → 0 ≤ E x ∧ E x < D) :
    zsum xs (fun x => floorDiff (P x) (E x) D) =
      zsum xs (fun x => carry (P x) (E x) D) := by
  apply zsum_congr
  intro x hx
  exact small_offset_cancellation (P x) (E x) D hD (hE x hx).1 (hE x hx).2

theorem negative_numerator_control :
    floorDiff (-11) 2 5 = 1 ∧ floorDiff (-10) 2 5 = 0 := by
  decide

end CertifiedSieve.Cancellation

#print axioms CertifiedSieve.Cancellation.arbitrary_offset_decomposition
#print axioms CertifiedSieve.Cancellation.small_offset_cancellation
#print axioms CertifiedSieve.Cancellation.small_offset_zero_or_one
#print axioms CertifiedSieve.Cancellation.small_offset_eq_one_iff
#print axioms CertifiedSieve.Cancellation.small_offset_eq_zero_iff
#print axioms CertifiedSieve.Cancellation.short_root_iff
#print axioms CertifiedSieve.Cancellation.carry_iff_root_offset
#print axioms CertifiedSieve.Cancellation.small_offset_root_characterization
#print axioms CertifiedSieve.Cancellation.short_root_unique
#print axioms CertifiedSieve.Cancellation.root_offset_is_explicit
#print axioms CertifiedSieve.Cancellation.floorDiff_nonnegative
#print axioms CertifiedSieve.Cancellation.floorDiff_monotone_offset
#print axioms CertifiedSieve.Cancellation.single_step
#print axioms CertifiedSieve.Cancellation.zsum_add
#print axioms CertifiedSieve.Cancellation.zsum_congr
#print axioms CertifiedSieve.Cancellation.zsum_zero
#print axioms CertifiedSieve.Cancellation.sumUpto_congr
#print axioms CertifiedSieve.Cancellation.sumUpto_cutoff
#print axioms CertifiedSieve.Cancellation.sumUpto_zsum_exchange
#print axioms CertifiedSieve.Cancellation.floorDiff_eq_root_sum
#print axioms CertifiedSieve.Cancellation.floorDiff_eq_masked_root_sum
#print axioms CertifiedSieve.Cancellation.nonlinear_cancellation
#print axioms CertifiedSieve.Cancellation.small_offsets_sum_cancellation
#print axioms CertifiedSieve.Cancellation.negative_numerator_control
