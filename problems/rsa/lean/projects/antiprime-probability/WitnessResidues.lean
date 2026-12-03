import ModPowCert
import CertifiedWitness

/-! The Fermat congruence and shifted gcd in each of the eight Pocklington witness rows. -/

namespace Antiprime.CertifiedWitness

open Antiprime.ModPowCert

set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

theorem A_two_full : 3 ^ (A-1) % A = 1 :=
  pow_residue 3 (A-1) A 1 (by decide +kernel)

theorem A_two_short : (3 ^ ((A-1)/2) % A + A - 1).Coprime A :=
  shifted_coprime 3 A 2 (by decide +kernel)

theorem B_two_full : 3 ^ (B-1) % B = 1 :=
  pow_residue 3 (B-1) B 1 (by decide +kernel)

theorem B_two_short : (3 ^ ((B-1)/2) % B + B - 1).Coprime B :=
  shifted_coprime 3 B 2 (by decide +kernel)

theorem C_two_full : 5 ^ (C-1) % C = 1 :=
  pow_residue 5 (C-1) C 1 (by decide +kernel)

theorem C_two_short : (5 ^ ((C-1)/2) % C + C - 1).Coprime C :=
  shifted_coprime 5 C 2 (by decide +kernel)

theorem D_two_full : 7 ^ (D-1) % D = 1 :=
  pow_residue 7 (D-1) D 1 (by decide +kernel)

theorem D_two_short : (7 ^ ((D-1)/2) % D + D - 1).Coprime D :=
  shifted_coprime 7 D 2 (by decide +kernel)

theorem p_two_full : 5 ^ (p-1) % p = 1 :=
  pow_residue 5 (p-1) p 1 (by decide +kernel)

theorem p_two_short : (5 ^ ((p-1)/2) % p + p - 1).Coprime p :=
  shifted_coprime 5 p 2 (by decide +kernel)

theorem p_private_full : 2 ^ (p-1) % p = 1 :=
  pow_residue 2 (p-1) p 1 (by decide +kernel)

theorem p_private_short : (2 ^ ((p-1)/A) % p + p - 1).Coprime p :=
  shifted_coprime 2 p A (by decide +kernel)

theorem q_two_full : 11 ^ (q-1) % q = 1 :=
  pow_residue 11 (q-1) q 1 (by decide +kernel)

theorem q_two_short : (11 ^ ((q-1)/2) % q + q - 1).Coprime q :=
  shifted_coprime 11 q 2 (by decide +kernel)

theorem q_private_full : 2 ^ (q-1) % q = 1 :=
  pow_residue 2 (q-1) q 1 (by decide +kernel)

theorem q_private_short : (2 ^ ((q-1)/C) % q + q - 1).Coprime q :=
  shifted_coprime 2 q C (by decide +kernel)

end Antiprime.CertifiedWitness
