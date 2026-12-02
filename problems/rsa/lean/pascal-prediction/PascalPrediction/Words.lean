import PascalPrediction.Arithmetic
import PascalPrediction.Challenge
import Mathlib.RingTheory.Coprime.Lemmas

namespace PascalPrediction.Words
open PascalPrediction.Challenge PascalPrediction.Arithmetic

/-- Nine modular Newton steps from one give 512 bits for an odd integer.
The finite certificate below directly checks each resulting word. -/
def inverseApprox (r : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 =>
    let z := inverseApprox r j
    (z*(2-r*z)) % (2:ℤ)^463

def candidateWord (r : ℕ) : ℤ :=
  ((N:ℤ)*inverseApprox r 9 - (((r-1)/2:ℕ):ℤ)) % (2:ℤ)^463

def residual (c x : ℤ) := x^2+(2*c-1)*x-2*(N:ℤ)

def valid (r : ℕ) : Bool := decide (r%2=1 ∧ r < 2^464 ∧
    0 ≤ candidateWord r ∧ candidateWord r < (2:ℤ)^463 ∧
    (2:ℤ)^464 ∣ residual (candidateWord r) r)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 20000

theorem finite_words : menu.all valid=true := by decide +kernel

/-- For each of the 97 candidates, its 463-bit word differs from the arithmetic
word of every possible ordered odd factorization of the public N. -/
theorem wrong_word {r p q : ℕ} (hr : r ∈ menu) (prod : p*q=N)
    (order : q ≤ p) (odd : q%2=1) :
    ¬ (2:ℤ)^463 ∣ (word p q:ℤ)-candidateWord r := by
  intro hbits
  obtain ⟨z,hz⟩ := hbits
  have certified := List.all_eq_true.mp finite_words r hr
  have hc : r%2=1 ∧ r<2^464 ∧ 0≤candidateWord r ∧
      candidateWord r<(2:ℤ)^463 ∧ (2:ℤ)^464 ∣ residual (candidateWord r) r := by
    simpa [valid] using certified
  have hprod : (p:ℤ)*q=(N:ℤ) := by exact_mod_cast prod
  have hh := root_eqn order odd
  have hqroot : (2:ℤ)^464 ∣ residual (candidateWord r) q := by
    refine ⟨-z*(q:ℤ), ?_⟩
    unfold residual
    linear_combination hh+2*hprod-(2*(q:ℤ))*hz
  have ro : Odd (r:ℤ) := ⟨(r/2:ℕ), by omega⟩
  have qo : Odd (q:ℤ) := ⟨(q/2:ℕ), by omega⟩
  obtain ⟨u,hu⟩ := ro
  obtain ⟨v,hv⟩ := qo
  have twoUnit : IsCoprime (2:ℤ) ((r:ℤ)+q+(2*candidateWord r-1)) :=
    ⟨-(u+v+candidateWord r),1,by rw [hu,hv]; ring⟩
  have hd : (2:ℤ)^464 ∣ (r:ℤ)-q :=
    root_difference (n:=(N:ℤ)) (c:=candidateWord r) hc.2.2.2.2 hqroot twoUnit.pow_left
  have sq : q*q ≤ N := by rw [← prod]; exact Nat.mul_le_mul_right q order
  have limit : N < 2^464*2^464 := by decide +kernel
  have qmax : q < 2^464 := by
    by_contra! h
    exact (not_le_of_gt limit) ((Nat.mul_le_mul h h).trans sq)
  have rmax : (r:ℤ) < (2:ℤ)^464 := by exact_mod_cast hc.2.1
  have qmax' : (q:ℤ) < (2:ℤ)^464 := by exact_mod_cast qmax
  obtain ⟨j,hj⟩ := hd
  norm_num1 at rmax qmax' hj
  have eq : r=q := by omega
  apply excludes_every_candidate hr
  rw [eq, ← prod]
  exact ⟨p, Nat.mul_comm _ _⟩

#print axioms finite_words
#print axioms wrong_word
end PascalPrediction.Words
