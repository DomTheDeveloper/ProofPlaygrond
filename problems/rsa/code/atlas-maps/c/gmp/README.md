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
    Lehman → Pollard p-1 → Williams p+1 → Brent's rho → ECM (off by default)

The final stage is **Lenstra ECM** (stage 1, Montgomery curves, Suyama
parametrization) with an optional **stage 2** (standard continuation over primes
in `(B1, B2]`) — the "different factor-discovery backend" flagged in the
From-Residues-to-Recovery report. Stage 1 finds a factor `p` when some curve's
group order mod `p` is `B1`-smooth; stage 2 also catches orders that are
`B1`-smooth except for one prime in `(B1, B2]`. Its reach is governed by the
smaller factor, not the balance, so it is extra probes for unexpected moderate
factors, **not** a balanced-RSA breakthrough. Off by default (`--ecm-curves 0`);
set `--ecm-curves C --ecm-b1 B1 [--ecm-b2 B2]` to enable it. Point arithmetic is
XZ-projective mod N, so a non-invertible denominator is itself a factor. The
stage-2 here is the simple (non-amortized) continuation: one scalar multiple
`ell*Q` per prime, Z-coordinates accumulated into a single gcd.

Every returned pair is a proper integer split checked by exact multiplication;
an exhausted budget prints `unknown`, never a primality claim. The residue,
progression, missing-sum and HH/cover sieves remain in the Python reference;
porting those (they need the atlas residue index) is a later increment. ECM is
a classical bounded method (above); no quadratic sieve, NFS, or new factoring
exponent is added.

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
`--rho-steps R`, `--rho-restarts K`, `--ecm-curves C`, `--ecm-b1 B1`,
`--ecm-b2 B2`. Defaults mirror `factor_portfolio.py` plus ECM off (Fermat 16,
Lehman off, p-1 bound 1000, p+1 off, rho 50000 steps / 4 restarts, ECM 0 curves).

```sh
./atlasfactor_gmp 1000000007000000011 --ecm-curves 300 --ecm-b1 5000
# {"status":"factored","method":"ecm","factors":[709,1410437245416079]}
```

## Equivalence to the Python reference

```sh
make check          # python3 check_c_factor.py
```

Runs this binary and Python `factor_integer` on a battery of semiprimes, a prime
cube, and primes, and asserts they agree on status and on the exact split (a
semiprime's factorization is unique, so any correct stage yields the same pair);
it also confirms the Lehman and p+1 stages fire on tuned inputs. A correctness
cross-check against the audited reference, not a factoring benchmark.

## Backend stage-cost comparison

```sh
python3 bench_backends.py
```

Times p-1, Brent rho, ECM stage 1, and ECM stage 1+2 **in isolation** (all other
stages off) at fixed budgets, addressing the From-Residues-to-Recovery runtime
question (where p-1 + rho were 98.48% of the Python solver's time). Recorded run:
on 48–60-bit synthetic semiprimes every stage splits in ~2–6 ms; on a **928-bit**
challenge (cost-only — nothing factors a balanced 928-bit N) the basic p-1/rho
ops are cheap (~6–7 ms at tiny budgets) while **ECM stage 2 costs ~0.4 s for only
2 curves**, because each ECM point operation is several big-integer
multiplications and stage 2 runs many per-prime ladders. Honest takeaway: ECM is
worth enabling when a *moderate* factor is plausible (few curves suffice); it is
not a blanket speed-up over p-1/rho at large N, and it does not change the
balanced-RSA picture. This is a cost measurement, not a factoring result.
