import Bridge.Cut
import Init.Data.Nat.PowMod

namespace Bridge

/-- One of the degree-three fold numerators on even Pascal rows. The bit
    algorithm keeps every modular power reduced during exponentiation. -/
def foldCandidate (N : ℕ) :=
  Nat.gcd N (Nat.powMod 2 ((2*N).sqrt) N + (N-1))

theorem foldCandidate_eq (N : ℕ) (hn : 0<N) :
    foldCandidate N = Nat.gcd N (2^((2*N).sqrt)-1) := by
  let z := 2^((2*N).sqrt)
  have hz : 1≤z := Nat.one_le_two_pow
  have he : z+(N-1)=(z-1)+N := by omega
  unfold foldCandidate
  rw [Nat.powMod_def]
  change Nat.gcd N (z%N + (N-1)) = Nat.gcd N (z-1)
  calc Nat.gcd N (z%N+(N-1)) = Nat.gcd ((z%N+(N-1))%N) N := Nat.gcd_rec ..
       _ = Nat.gcd ((z-1)%N) N := by rw [Nat.mod_add_mod,he,Nat.add_mod_right]
       _ = Nat.gcd N (z-1) := (Nat.gcd_rec ..).symm

end Bridge
