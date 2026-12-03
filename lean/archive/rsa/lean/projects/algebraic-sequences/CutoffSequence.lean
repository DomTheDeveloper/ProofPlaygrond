import Std

/-!
# Exact cutoff sequences and geometric segments

Public byline: Dom the Developer.

This Std-only companion proves an elementary prefix-product cutoff under
an explicit least-divisor hypothesis, finite extraction, an explicit
run-length encoding, and natural-number geometric-segment identities.
It does not formalize the whole paper or provide an RSA solver.
-/

set_option autoImplicit false

namespace DomTheDeveloper.AlgebraicSequences

def indicator (N d : Nat) : Nat := if d ∣ N then 1 else 0

/-- Prefix product of the first `n` factors `1 - f j`. -/
def survival (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => survival f n * (1 - f n)

theorem survival_exact (f : Nat → Nat) (r : Nat)
    (hbefore : ∀ j : Nat, j < r → f j = 0) (hfirst : f r = 1)
    (n : Nat) : survival f n = if n ≤ r then 1 else 0 := by
  induction n with
  | zero => simp [survival]
  | succ n ih =>
      by_cases hlt : n < r
      · have hle : n ≤ r := by omega
        have hnext : n + 1 ≤ r := by omega
        simp [survival, ih, hbefore n hlt, hle, hnext]
      · by_cases heq : n = r
        · subst n
          simp [survival, hfirst]
        · have hle : ¬ n ≤ r := by omega
          have hnext : ¬ n + 1 ≤ r := by omega
          simp [survival, ih, hle, hnext]

/-- Explicit mathematical premise, not a factor-discovery procedure. -/
def IsLeastNontrivialDivisor (N q : Nat) : Prop :=
  2 ≤ q ∧ q ∣ N ∧ ∀ d : Nat, 2 ≤ d → d < q → ¬ d ∣ N

/-- The original one-indexed product starts with divisibility by two. -/
def A (N k : Nat) : Nat :=
  survival (fun j => indicator N (j + 2)) (k - 1)

theorem A_exact (N q k : Nat) (hq : IsLeastNontrivialDivisor N q)
    (hk : 1 ≤ k) : A N k = if k < q then 1 else 0 := by
  have hq2 : 2 ≤ q := hq.1
  have hb : ∀ j : Nat, j < q - 2 → indicator N (j + 2) = 0 := by
    intro j hj
    have hn : ¬ (j + 2) ∣ N := hq.2.2 (j + 2) (by omega) (by omega)
    simp [indicator, hn]
  have hf : indicator N ((q - 2) + 2) = 1 := by
    have he : (q - 2) + 2 = q := by omega
    rw [he]
    simp [indicator, hq.2.1]
  unfold A
  rw [survival_exact (fun j => indicator N (j + 2)) (q - 2) hb hf]
  have he : k - 1 ≤ q - 2 ↔ k < q := by omega
  simp only [he]

theorem A_first_zero (N q : Nat) (hq : IsLeastNontrivialDivisor N q) :
    A N q = 0 := by
  have hq2 : 2 ≤ q := hq.1
  rw [A_exact N q q hq (by omega)]
  simp

theorem A_last_one (N q : Nat) (hq : IsLeastNontrivialDivisor N q) :
    A N (q - 1) = 1 := by
  have hq2 : 2 ≤ q := hq.1
  rw [A_exact N q (q - 1) hq (by omega)]
  have h : q - 1 < q := by omega
  simp [h]

/-- Zero-indexed run of `r` ones followed by zeros. -/
def run (r k : Nat) : Nat := if k < r then 1 else 0

def prefixSum (r : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => prefixSum r M + run r M

theorem run_one_iff (r k : Nat) : run r k = 1 ↔ k < r := by
  simp [run]

theorem run_zero_iff (r k : Nat) : run r k = 0 ↔ r ≤ k := by
  simp [run, Nat.not_lt]

theorem transition_iff (r k : Nat) :
    (run r k = 1 ∧ run r (k + 1) = 0) ↔ r = k + 1 := by
  rw [run_one_iff, run_zero_iff]
  omega

theorem prefixSum_eq_min (r M : Nat) : prefixSum r M = min r M := by
  induction M with
  | zero => simp [prefixSum]
  | succ M ih =>
      simp only [prefixSum, ih]
      by_cases h : M < r
      · simp only [run, ite_eq_left h]
        omega
      · simp only [run, ite_eq_right h]
        omega

theorem prefixSum_full (r M : Nat) (h : r ≤ M) : prefixSum r M = r := by
  rw [prefixSum_eq_min, Nat.min_eq_left h]

theorem A_shifted (N q k : Nat) (hq : IsLeastNontrivialDivisor N q) :
    A N (k + 1) = run (q - 1) k := by
  rw [A_exact N q (k + 1) hq (by omega)]
  unfold run
  have hq2 : 2 ≤ q := hq.1
  have he : k + 1 < q ↔ k < q - 1 := by omega
  simp only [he]

def sumA (N : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => sumA N M + A N (M + 1)

theorem sumA_eq_prefixSum (N q M : Nat)
    (hq : IsLeastNontrivialDivisor N q) :
    sumA N M = prefixSum (q - 1) M := by
  induction M with
  | zero => rfl
  | succ M ih =>
      simp only [sumA, prefixSum, ih, A_shifted N q M hq]

theorem exact_extraction (N q M : Nat)
    (hq : IsLeastNontrivialDivisor N q) (hM : q ≤ M) :
    1 + sumA N M = q := by
  rw [sumA_eq_prefixSum N q M hq]
  rw [prefixSum_full (q - 1) M (by omega)]
  have hq2 : 2 ≤ q := hq.1
  omega

def encodeRun (q : Nat) : Nat := q - 1

def decodeRun (r : Nat) : Nat := r + 1

theorem decode_encode (q : Nat) (hq : 0 < q) :
    decodeRun (encodeRun q) = q := by
  unfold decodeRun encodeRun
  omega

theorem encode_decode (r : Nat) : encodeRun (decodeRun r) = r := by
  simp [encodeRun, decodeRun]

/-- A finite geometric segment evaluated at a natural-number argument. -/
def geom (z : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => geom z r + z ^ r

theorem geom_succ (z r : Nat) : geom z (r + 1) = geom z r + z ^ r := by
  rfl

theorem geom_append (z r s : Nat) :
    geom z (r + s) = geom z r + z ^ r * geom z s := by
  induction s with
  | zero => simp [geom]
  | succ s ih =>
      change geom z (r + s) + z ^ (r + s) =
        geom z r + z ^ r * (geom z s + z ^ s)
      rw [ih, Nat.pow_add, Nat.mul_add, Nat.add_assoc]

/-- Subtraction-free telescoping identity, valid also at `z = 0`. -/
theorem geom_balance (z r : Nat) :
    geom z r + z ^ r = 1 + z * geom z r := by
  induction r with
  | zero => simp [geom]
  | succ r ih =>
      calc
        geom z (r + 1) + z ^ (r + 1) =
            (geom z r + z ^ r) + z ^ r * z := by
              rw [geom_succ, Nat.pow_succ]
        _ = (1 + z * geom z r) + z ^ r * z :=
              congrArg (fun t => t + z ^ r * z) ih
        _ = 1 + z * (geom z r + z ^ r) := by
              rw [Nat.mul_add, Nat.mul_comm (z ^ r) z]
              omega
        _ = 1 + z * geom z (r + 1) := by rw [geom_succ]

theorem geom_at_one (r : Nat) : geom 1 r = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [geom, ih]

end DomTheDeveloper.AlgebraicSequences

#print axioms DomTheDeveloper.AlgebraicSequences.survival_exact
#print axioms DomTheDeveloper.AlgebraicSequences.A_exact
#print axioms DomTheDeveloper.AlgebraicSequences.A_first_zero
#print axioms DomTheDeveloper.AlgebraicSequences.A_last_one
#print axioms DomTheDeveloper.AlgebraicSequences.run_one_iff
#print axioms DomTheDeveloper.AlgebraicSequences.run_zero_iff
#print axioms DomTheDeveloper.AlgebraicSequences.transition_iff
#print axioms DomTheDeveloper.AlgebraicSequences.prefixSum_eq_min
#print axioms DomTheDeveloper.AlgebraicSequences.prefixSum_full
#print axioms DomTheDeveloper.AlgebraicSequences.A_shifted
#print axioms DomTheDeveloper.AlgebraicSequences.sumA_eq_prefixSum
#print axioms DomTheDeveloper.AlgebraicSequences.exact_extraction
#print axioms DomTheDeveloper.AlgebraicSequences.decode_encode
#print axioms DomTheDeveloper.AlgebraicSequences.encode_decode
#print axioms DomTheDeveloper.AlgebraicSequences.geom_succ
#print axioms DomTheDeveloper.AlgebraicSequences.geom_append
#print axioms DomTheDeveloper.AlgebraicSequences.geom_balance
#print axioms DomTheDeveloper.AlgebraicSequences.geom_at_one
