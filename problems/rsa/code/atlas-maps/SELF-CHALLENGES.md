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
| **Non-standard** (one planted weakness) | **4096-bit** in ~1.4 s | Fermat (close primes) |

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

Same `N = p·q`, but each family has a single classic flaw. **21/21 cracked, every
answer verified, up to 4096 bits.**

| family | weakness | method | sizes cracked | time at the top |
| --- | --- | --- | --- | ---: |
| `fermat_close` | `|p−q|` tiny | Fermat | 128 … **4096** | 1.4 s @ 4096b |
| `small_factor` | one ~24-bit factor | Pollard rho | 128 … **4096** | 4.5 s @ 4096b |
| `smooth_p_minus_1` | `p−1` is 5000-smooth | Pollard p−1 | 128 … 1024 | 29.8 s @ 1024b |
| `lehman_ratio` | `q ≈ k·p`, small `k` | Lehman / Hart | 96 … 512 | 10.5 s @ 512b |

Representative rows (full table in the results JSON):

| challenge | bits | time | method | correct |
| --- | ---: | ---: | --- | --- |
| fermat-close-2048b | 2047 | 0.21 s | fermat | ✓ |
| fermat-close-4096b | 4095 | 1.43 s | fermat | ✓ |
| small-factor-2048b | 2048 | 0.67 s | rho | ✓ |
| small-factor-4096b | 4096 | 4.45 s | rho | ✓ |
| smooth-pm1-1024b | 1023 | 29.76 s | p−1 | ✓ |
| lehman-ratio-512b | 509 | 10.46 s | hart | ✓ |

## The takeaway

A 4096-bit `fermat_close` modulus (`|p−q|` small) dies in **1.4 seconds**; a
159-bit *standard* one takes **165 seconds** and 160-bit-plus standard moduli are
simply out of reach. Four-thousand-ninety-six is ~26× the bit length and ~2⁶⁰× the
magnitude of the largest standard modulus we cracked — and it is *easier*, because
`|p−q|` being small means `a = (p+q)/2 ≈ ⌈√N⌉` and Fermat finds it in a handful of
steps no matter how big `N` is.

This is exactly why RSA key generation mandates independent random primes of equal
size with `|p−q|` not small, `p±1` not smooth, and no small factors. Defeating a
non-standard 4096-bit modulus says nothing about a standard one; it only shows what
a factorer attacks — structure. None of this threatens correctly generated RSA.
