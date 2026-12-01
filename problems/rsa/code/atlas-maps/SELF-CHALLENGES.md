# Self-generated factoring challenges — standard vs non-standard

A reproducible ladder of our own RSA-style moduli, from 8 bits to 4096, split so
the one thing that matters is impossible to miss: **structure, not size, is what a
general factorer exploits.** A *perfectly generated* RSA modulus is out of reach a
little past 150 bits in pure Python; a modulus with a single textbook weakness
falls at **4096 bits in seconds**.

- Generate: `python3 gen_self_challenges.py` → [`codes/self_challenges.json`](codes/self_challenges.json) (seeded, every `p·q=N` and primality verified)
- Solve:    `python3 solve_self_challenges.py` → [`codes/self_challenge_results.json`](codes/self_challenge_results.json)

Each factorization runs in a child process with a hard wall-clock cap. Standard
moduli are attempted up to 160 bits (above that they are recorded as the wall, not
attempted — that is the RSA security assumption, not a gap in effort). Every
non-standard modulus is attempted regardless of size.

## Largest cracked

| section | largest cracked | how |
| --- | --- | --- |
| **Standard** (balanced, no structure) | **159-bit** in ~165 s | SIQS (self-initializing quadratic sieve) |
| **Non-standard** (one planted weakness) | **8192-bit** in ~9.7 s | Fermat (close primes) |

The honest ceiling for *balanced* factoring in this pure-Python toolkit is ~150–160
bits within a minute or two (128-bit 33 s, 159-bit 165 s, both SIQS). That is the
real answer to "what's the largest you've cracked": **159 bits balanced**. Larger
balanced moduli are the whole point of RSA — RSA-2048 is 2048 bits and remains far
beyond any classical method at any practical scale.

## Section A — STANDARD (perfectly done balanced RSA)

Two independent random primes of equal size; no exploitable structure. 11/21
cracked; the rest mark the wall.

| challenge | bits | outcome | time | method |
| --- | ---: | --- | ---: | --- |
| std-8b | 8 | factored | 0.0 s | trial |
| std-16b | 15 | factored | 0.0 s | trial |
| std-24b | 24 | factored | 0.0 s | trial |
| std-32b | 32 | factored | 0.003 s | trial |
| std-48b | 48 | factored | 0.009 s | rho |
| std-64b | 64 | factored | 0.096 s | rho |
| std-80b | 80 | factored | 0.047 s | p−1 |
| std-96b | 96 | factored | 4.6 s | ECM |
| std-112b | 112 | factored | 3.6 s | p−1 |
| std-128b | 128 | factored | 33.3 s | SIQS |
| std-160b | 159 | **factored** | 164.9 s | SIQS |
| std-192b … std-4096b | 191–4095 | wall (not attempted) | — | — |

The method column is itself the story: tiny N falls to trial division, small N to
Pollard rho / p−1 / ECM (these catch *lucky* structure — a small factor, a smooth
`p−1`, a medium factor — that random primes occasionally have), and only the
genuinely balanced, structure-free split past ~90 bits forces the sub-exponential
SIQS. SIQS then climbs ~30 s → ~165 s from 128 → 159 bits, and the super-polynomial
cost takes over from there.

## Section B — NON-STANDARD (one planted weakness each)

Same `N = p·q`, but each family has a single classic flaw. **35/37 cracked, every
answer verified, up to 8192 bits** (the 2 misses are pure-Python ECM *budget*
timeouts, below — not mechanism failures).

| family | weakness | method | sizes cracked | time at the top |
| --- | --- | --- | --- | ---: |
| `fermat_close` | `|p−q|` tiny | Fermat | 128 … **8192** | 9.7 s @ 8192b |
| `fermat_near_square` | `p`, `q` consecutive primes (N≈a²) | Fermat | 128 … **8192** | 9.5 s @ 8192b |
| `small_factor` | one ~24-bit factor | Pollard rho | 128 … **8192** | 29.2 s @ 8192b |
| `smooth_p_minus_1` | `p−1` is 5000-smooth | Pollard p−1 | 128 … 1024 | 27.8 s @ 1024b |
| `smooth_p_plus_1` | `p+1` is 5000-smooth | Williams p+1 | 128 … 1024 | 28.8 s @ 1024b |
| `lehman_ratio` | `q ≈ k·p`, small `k` | Lehman / Hart | 96 … 512 | 11.8 s @ 512b |
| `ecm_smooth_order` | one ~48-bit factor | ECM | 160 (3.7 s) | 192/224 exceed the 200 s budget |

`ecm_smooth_order` is the honest boundary of the *pure-Python* toolkit: ECM finds
the 48-bit factor at 160 bit in 3.7 s, but at 192/224 bit it exceeds the 200 s
wall-clock cap — pure-Python ECM's modular arithmetic grows with the modulus, so
the medium-factor tier is the slowest (the same tier that bounds the balanced
ceiling). The factor is findable; the budget, not the method, runs out — and the
**C backend closes it**: `c/factor` (GMP Lenstra ECM, Montgomery/Suyama, built with
`make factor`) cracks the 192-bit case in **3.9 s** and the 224-bit case in **5.0 s**
via `lenstra_ecm`, both well inside budget. So the gap is implementation speed, not
method; the C ECM clears the medium-factor tier that pure Python cannot.

Representative rows (full table in the results JSON):

| challenge | bits | time | method | correct |
| --- | ---: | ---: | --- | --- |
| fermat-close-4096b | 4096 | 1.31 s | fermat | ✓ |
| fermat-close-8192b | 8192 | 9.67 s | fermat | ✓ |
| small-factor-4096b | 4096 | 4.25 s | rho | ✓ |
| small-factor-8192b | 8192 | 29.24 s | rho | ✓ |
| fermat-near-square-8192b | 8192 | 9.46 s | fermat | ✓ |
| smooth-pm1-1024b | 1023 | 27.81 s | p−1 | ✓ |
| smooth-pp1-1024b | 1024 | 28.76 s | p+1 (Williams) | ✓ |
| lehman-ratio-512b | 509 | 11.78 s | hart | ✓ |
| ecm-smooth-order-160b | 160 | 3.67 s | ecm | ✓ |

## Section C — structured / side-information weaknesses

These do not fit the "factor `N` alone" harness — they need either a leak or a
public structural parameter — so they live in their own verified modules:

| attack | module | what it needs | result |
| --- | --- | --- | --- |
| **Partial key exposure** (Coppersmith) | `known_bits_challenges.py` | `N` + the top ~half bits of `p` | recovers `p` at 64–320 bit (0.6–29 s); **fails** once >half of `p`'s bits are hidden — the `N^{1/4}` wall |
| **ROCA** (CVE-2017-15361) | `roca.py` | `N` of the form `p=k·M+65537^a mod M` (public `M`) | exact fingerprint **detection** at 128–1024 bit (0 false positives on random `N`); **recovery** at 128-bit via known-residue Coppersmith |
| **Low private exponent** (Wiener) | `low_exponent.py` | `N` + public exponent `e` | breaks small-`d` keys (`d < N^{1/4}`) from `(N,e)` by continued fractions, 256–2048 bit; a normal full-size-`d` key is untouched. Boneh–Durfee lattice lifts the bound to `N^{0.292}` |

Both are honest about scope: known-bits is factoring *with a leak*, not from `N`;
ROCA's detector is the real CVE fingerprint. `roca_mprime.py` adds the real
**M′ order-reduction** (Howgrave-Graham): from a primorial base it greedily keeps
the primes buying the most bits per unit of subgroup-order, picking the largest
divisor `M′ | M` with a brute-forceable order. The verified reach table shows the
mechanism scaling — brute cap 1 200 → `M′`=127 bit → **512-bit reachable**, cap
12 000 → ~1024-bit — and it **recovers a 199-bit key** (up from the naive 128).
Reaching 512/1024-bit *recovery* in pure Python is a **compute** wall (the real
attack pairs those brute ranges with an optimized C/Sage lattice over CPU-weeks),
not a mechanism gap. Neither attack touches a structure-free modulus.

## The takeaway

An 8192-bit `fermat_close` modulus (`|p−q|` small) dies in **~10 seconds**; a
159-bit *standard* one takes **165 seconds** and 160-bit-plus standard moduli are
simply out of reach. Eight-thousand-one-hundred-ninety-two is ~51× the bit length
of the largest standard modulus we cracked — and it is *easier*, because `|p−q|`
being small means `a = (p+q)/2 ≈ ⌈√N⌉` and Fermat finds it in a handful of steps no
matter how big `N` is. The `smooth_p±1` families are the same lesson from the other
side: Pollard p−1 and Williams p+1 crack a 1024-bit modulus in ~28 s when `p−1` (or
`p+1`) is smooth, regardless of size.

This is exactly why RSA key generation mandates independent random primes of equal
size with `|p−q|` not small, `p±1` not smooth, and no small factors. Defeating a
non-standard 4096-bit modulus says nothing about a standard one; it only shows what
a factorer attacks — structure. None of this threatens correctly generated RSA.
