# Arbitrary-precision companion (C + GMP)

`atlasfactor_gmp` is the bignum companion to the word-size [`../atlasfactor.c`](../),
covering the range that port deliberately skips: inputs `N ≥ 2^63`, up to the
balanced 128–256 bit atlas challenges. It uses GMP arbitrary-precision integers
— whose `mpn` layer already ships hand-tuned per-CPU assembly, as the parent
README notes — so "C + GMP" is the sensible route above word size.

It implements the deterministic classical stages of the Python
`factor_portfolio.py`, in order, with identical budget semantics and the same
`verified_pair` discipline:

    trial division (to 199) → even → perfect square → Fermat prefix →
    Lehman → Pollard p-1 → Williams p+1 → Brent's rho

Every returned pair is a proper integer split checked by exact multiplication;
an exhausted budget prints `unknown`, never a primality claim. The residue,
progression, missing-sum and HH/cover sieves remain in the Python reference;
porting those (they need the atlas residue index) is a later increment. No ECM,
quadratic sieve, NFS, or new factoring exponent is added.

## Build

Requires a C compiler and GMP development headers (`libgmp-dev`).

```sh
make                # cc -O2 -Wall -Wextra -o atlasfactor_gmp factor.c -lgmp
```

## Use

```sh
./atlasfactor_gmp 47897
# {"status":"factored","method":"fermat_prefix","factors":[211,227]}

./atlasfactor_gmp 2111477 --fermat 0 --pm1 0 --rho-steps 0 --lehman-mult 400 --lehman-sq 200000
# {"status":"factored","method":"lehman","factors":[211,10007]}

./atlasfactor_gmp 839002517 --fermat 0 --pm1 0 --rho-steps 0 --pp1 64
# {"status":"factored","method":"williams_pplus1","factors":[839,1000003]}
```

Flags: `--fermat S`, `--lehman-mult M`, `--lehman-sq Z`, `--pm1 B`, `--pp1 B`,
`--rho-steps R`, `--rho-restarts K`. Defaults mirror `factor_portfolio.py`
(Fermat 16, Lehman off, p-1 bound 1000, p+1 off, rho 50000 steps / 4 restarts).

## Equivalence to the Python reference

```sh
make check          # python3 check_c_factor.py
```

Runs this binary and Python `factor_integer` on a battery of semiprimes, a prime
cube, and primes, and asserts they agree on status and on the exact split (a
semiprime's factorization is unique, so any correct stage yields the same pair);
it also confirms the Lehman and p+1 stages fire on tuned inputs. A correctness
cross-check against the audited reference, not a factoring benchmark.
