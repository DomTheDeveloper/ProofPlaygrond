import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic

/-! Binary root decoder reused from the preceding PrimeSeparation development. -/
namespace PrimePowerDecoder

/-- Exactly k binary comparisons, high bit first. -/
def rootBits (x e : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
    if (lo+2^k)^e ≤ x then rootBits x e k (lo+2^k) else rootBits x e k lo

theorem rootBits_exact (a e k lo : ℕ) (he : 0 < e) (hl : lo ≤ a) (hu : a < lo+2^k) :
    rootBits (a^e) e k lo = a := by
  induction k generalizing lo with
  | zero => simp [rootBits] at *; omega
  | succ k ih =>
    simp only [rootBits, Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    rw [pow_succ] at hu
    split
    · apply ih <;> omega
    · apply ih <;> omega

def rootCandidate (x e : ℕ) := rootBits x e (x.log2+1) 0

def decodeAux (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,1)
  | k+1 =>
    if (rootCandidate x (k+1))^(k+1) = x then (rootCandidate x (k+1),k+1) else decodeAux x k

def decode (x : ℕ) := decodeAux x (x.log2+1)

private theorem max_exponent {u e p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d)
    (hle : d ≤ e) (h : u^e = p^d) : e = d ∧ u = p := by
  have he : 0 < e := by omega
  have hu : 0 < u := by
    by_contra! z
    have zero : u = 0 := by omega
    have nonzero : 0 < p^d := Nat.pow_pos hp.pos
    rw [zero, Nat.zero_pow he] at h
    omega
  have divides : p ∣ u := hp.dvd_of_dvd_pow (h ▸ dvd_pow_self p (by omega : d ≠ 0))
  have ple := Nat.le_of_dvd hu divides
  have le : p^e ≤ p^d := h ▸ Nat.pow_le_pow_left ple e
  have eq : e = d := by
    by_contra ne
    have bad := Nat.pow_lt_pow_right hp.one_lt (by omega : d < e)
    omega
  subst e
  exact ⟨rfl, le_antisymm ((Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp h.le) ple⟩

private theorem decodeAux_prime_power (p d K : ℕ) (hp : Nat.Prime p) (hd : 0 < d)
    (hK : d ≤ K) : decodeAux (p^d) K = (p,d) := by
  induction K with
  | zero => omega
  | succ k ih =>
    unfold decodeAux
    split
    · rename_i eq
      obtain ⟨he, hu⟩ := max_exponent hp hd hK eq
      exact Prod.ext hu he
    · rename_i ne
      apply ih
      by_contra! tooLow
      have eq : k+1 = d := by omega
      subst d
      have upper : p < 0+2^((p^(k+1)).log2+1) := by
        simpa using lt_of_le_of_lt (Nat.le_pow (a := p) (by omega : 0 < k+1)) Nat.lt_log2_self
      have right := rootBits_exact p (k+1) ((p^(k+1)).log2+1) 0 (by omega) (by omega) upper
      apply ne
      simp only [rootCandidate, right]

theorem decode_prime_power (p d : ℕ) (hp : Nat.Prime p) (hd : 0 < d) :
    decode (p^d) = (p,d) := by
  have h := (Nat.le_log2 (pow_ne_zero _ hp.ne_zero)).mpr (Nat.pow_le_pow_left hp.two_le d)
  exact decodeAux_prime_power _ _ _ hp hd (by omega)

end PrimePowerDecoder
