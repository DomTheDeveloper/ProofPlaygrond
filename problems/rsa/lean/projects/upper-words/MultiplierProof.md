# Existence of a useful multiplier

For distinct odd primes p and q, write N = pq. Because 4 is invertible modulo each prime, the Chinese remainder theorem gives a unique residue X modulo N satisfying

    4X ≡ −1 (mod p),    4X ≡ −3 (mod q).

Take 0 ≤ X < N and put A = 4X+1 and B = 4X+3. Then p divides A and q divides B, so N divides AB. Since B−A = 2, neither odd prime can divide both. Consequently gcd(A,N) = p and gcd(B,N) = q. Both A and B are positive odd integers smaller than 4N, giving an odd integer m = AB/N with 1 ≤ m < 16N.

Apply the verified decoder to mN = (4X+1)(4(X+1)−1). Its public radix is 4 and its offset is 1. The theorem `UpperWord.decode_family` returns A and B. The displayed gcds recover the original factors. This proves the proposition `SmallMultiplierExists` in the accompanying mathematical argument. Its full CRT derivation has not been kernel-checked here. The formal development checks decoder correctness, the concrete example and the extraction consequence of a useful multiplier.

The proof computes X from p and q. The open proposition `MultiplierSearch` asks for candidates computable from N at polynomial bit cost.
