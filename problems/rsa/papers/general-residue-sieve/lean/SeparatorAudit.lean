import Separator
open GeneralSieve
#print axioms gcd_proper_iff
#print axioms all_moduli
#print axioms general_sieve
#print axioms decoder
#print axioms checks_le
#print axioms stream_all_moduli
#eval Nat.gcd 77 (stream 77 1 [77,14])
#eval Nat.gcd 77 (stream 77 1 [14,22])
#eval Nat.gcd 77 (stream 77 1 [77,154])
#eval Nat.gcd 64 (stream 64 1 [8,8,64])
