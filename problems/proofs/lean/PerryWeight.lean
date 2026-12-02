import Std

/-!
# The range of OEIS A232245

Jon Perry proposed the range in 2013. Proof and formalization prepared for
Dominic Aziz Dabish (@DomTheDeveloper) with Codex.
-/
namespace PerryWeight

/-- Count the ones in the base-two expansion, least significant digit first. -/
def weight (n : Nat) : Nat :=
  if n = 0 then 0 else weight (n / 2) + n % 2
termination_by n
decreasing_by omega

def term (n : Nat) : Nat := weight n + weight (n ^ 2)

private theorem appendBit (n b : Nat) (hb : b < 2) :
    weight (2*n+b) = weight n+b := by
  by_cases zero : 2*n+b = 0
  · have h : n = 0 := by omega
    have h' : b = 0 := by omega
    simp [h, h']
  · rw [weight.eq_def (2*n+b), ite_eq_right zero]
    rw [show (2*n+b)/2 = n by omega, show (2*n+b)%2 = b by omega]

private theorem shift (n : Nat) : weight (2*n) = weight n := by
  simpa using appendBit n 0 (by decide)

private theorem lowOne (n t : Nat) :
    weight (n*2^(t+1)+1) = weight n+1 := by
  have shifts (k : Nat) : weight (n*2^k) = weight n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, shift, ih]
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, appendBit _ 1 (by decide), shifts]

private theorem tailOnes (a t : Nat) :
    weight ((a+1)*2^t-1) = weight a+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 0 < (a+1)*2^t := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    rw [Nat.pow_succ, ← Nat.mul_assoc,
        show (a+1)*2^t*2-1 = 2*((a+1)*2^t-1)+1 by omega,
        appendBit _ 1 (by decide), ih]
    omega

private theorem evenWitness (t : Nat) : term (2^(t+1)-1) = 2*(t+1) := by
  have h := Nat.two_pow_pos t
  have hn : weight (2^(t+1)-1) = t+1 := by
    simpa [weight.eq_def 0] using tailOnes 0 (t+1)
  have hw : weight (2^t-1) = t := by
    simpa [weight.eq_def 0] using tailOnes 0 t
  have sq : (2^(t+1)-1)^2 = (2*(2^t-1))*2^(t+1)+1 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2^t ≠ 0)
    rw [Nat.pow_succ 2 t, hu]
    simp only [Nat.succ_sub_one]
    have e : (u+1)*2-1 = 2*u+1 := by omega
    rw [e]
    grind
  unfold term
  rw [hn, sq, lowOne, shift, hw]
  omega

private theorem oddWitness (t : Nat) : term (3*2^(t+3)-1) = 2*t+7 := by
  have h := Nat.two_pow_pos t
  have hn : weight (3*2^(t+3)-1) = 1+(t+3) := by
    simpa only [show weight 2 = 1 by decide +kernel] using tailOnes 2 (t+3)
  have hw : weight (9*2^t-1) = 1+t := by
    simpa only [show weight 8 = 1 by decide +kernel] using tailOnes 8 t
  let u := 9*2^t-1
  have wm : weight (8*u+2) = weight u+1 := by
    rw [show 8*u+2 = 2*(2*(2*u)+1) by omega, shift, appendBit _ 1 (by decide), shift]
  have sq : (3*2^(t+3)-1)^2 = (8*u+2)*2^(t+3)+1 := by
    dsimp [u]
    obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2^t ≠ 0)
    rw [Nat.pow_add, hv]
    have e : 9*(v+1)-1 = 9*v+8 := by omega
    have f : 3*((v+1)*2^3)-1 = 24*v+23 := by omega
    rw [e, f]
    grind
  unfold term
  rw [hn, sq, show t+3 = (t+2)+1 by rfl, lowOne, wm]
  change 1+(t+2+1)+(weight (9*2^t-1)+1+1) = _
  omega

private theorem positiveWeight (n : Nat) (hn : 0 < n) : 0 < weight n := by
  rw [weight.eq_def, ite_eq_right (by omega)]
  by_cases h : n/2 = 0
  · omega
  · have := positiveWeight (n/2) (by omega)
    omega
termination_by n
decreasing_by omega

private theorem omissions (n : Nat) : term n ≠ 1 ∧ term n ≠ 3 := by
  by_cases hn : n ≤ 1
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide +kernel
  by_cases he : n%2 = 0
  · let q := n/2
    have eq : n = 2*q := by dsimp [q]; omega
    have hs : (2*q)^2 = 2*(2*(q^2)) := by grind
    have ht : term n = term q := by
      unfold term
      rw [eq, hs, shift, shift, shift]
    rw [ht]
    exact omissions q
  · have hsq : n^2 = 2*((n^2)/2)+1 := by
      have hmod : n^2 % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, show n%2 = 1 by omega]
      omega
    have hhalf : 0 < n^2/2 := by
      have : 2 ≤ n*n := Nat.le_trans (by omega : 2 ≤ n) (Nat.le_mul_self n)
      rw [Nat.pow_two]; omega
    have w1 := positiveWeight (n/2) (by omega)
    have w2 := positiveWeight (n^2/2) hhalf
    have a : weight n = weight (n/2)+1 := by
      conv => lhs; rw [show n = 2*(n/2)+1 by omega, appendBit _ 1 (by decide)]
    have b : weight (n^2) = weight (n^2/2)+1 := by
      conv => lhs; rw [hsq, appendBit _ 1 (by decide)]
    unfold term
    omega
termination_by n
decreasing_by omega

/-- The exact image of the sum of the binary weights of n and its square. -/
theorem range_iff (s : Nat) : (∃ n, term n = s) ↔ s ≠ 1 ∧ s ≠ 3 := by
  constructor
  · rintro ⟨n, rfl⟩
    exact omissions n
  · rintro ⟨h1, h3⟩
    by_cases small : s < 7
    · have : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide +kernel⟩
      · exact ⟨1, by decide +kernel⟩
      · exact ⟨3, by decide +kernel⟩
      · exact ⟨5, by decide +kernel⟩
      · exact ⟨7, by decide +kernel⟩
    · by_cases even : s%2 = 0
      · exact ⟨_, (evenWitness (s/2-1)).trans (by omega)⟩
      · exact ⟨_, (oddWitness ((s-7)/2)).trans (by omega)⟩

end PerryWeight

#print axioms PerryWeight.range_iff
