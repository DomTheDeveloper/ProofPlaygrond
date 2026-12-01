# Narrowing the factor sum S from N alone: what we found

`CHALLENGE-STRATEGY.md` named the one route here that could, in principle, reach a
balanced challenge without a small/smooth/close factor: an **N-only measurement that
narrows the factor sum `S = p + q`** enough to feed the missing-sum decoder
(`D = S² − 4N`; a square `D` with correct parity gives `p, q`, verified by product).
This is the measured answer. Instrument: [`../sum_locator.py`](../sum_locator.py);
study: [`../bench_s_narrowing.py`](../bench_s_narrowing.py); data:
[`../../../artifacts/solver-strength/portfolio-ext/s-narrowing.json`](../../../artifacts/solver-strength/portfolio-ext/s-narrowing.json).

## The cheap N-only constraints on S, and how much each removes

All computable in time polynomial in log N:

| Constraint | What it gives | Bits of S removed |
| --- | --- | --- |
| Interval | `S ∈ [2√N, 2.5√N]` (balanced; equal-bit RSA is tighter, `[2√N, 2.1213√N]`) | starting uncertainty ≈ **bits(N)/2** |
| Forced residue | `S ≡ s₀ (mod M)`, one class, from the degree-1 power-sum congruence refined by the mod-8 and mod-3 charts | **~2–4 bits, CONSTANT in N** |
| Residue sieve | for each odd prime ℓ∤N, `S²−4N` must be a square mod ℓ (necessary) | ~1 bit per prime, **but only by screening the interval** |

Measured on the 108 mirror codes (where the true `S = p+q` is known), across 330 to
2048 bits:

- **The true `S` is in the interval and in the forced class for all 108/108** — the
  narrowers are *sound*: they never exclude the real sum.
- **The forced residue removes only ~2–4 bits, and that number does not grow with N**
  (3.29 bits at 330-bit, 3.83 at 2048-bit). The determined modulus `M` for the linear
  sum is a small fixed constant; higher power-sum degrees pin `p^k+q^k`, not `S`.
- **The interval is ~bits(N)/2 wide** (163.8 bits at RSA-100's 330 bits; ~1020 at
  RSA-2048). So the *free* localisation of `S` leaves ~bits(N)/2 − 3 bits of
  uncertainty — still exponentially many candidates.

## Why the residue sieve is not a free lunch

The sieve conditions are cheap *per candidate*, and together they do pin `S` to its
true value — but only after **screening the interval**, and the screening count grows
like `2^(bits(N)/2)`. The study decodes balanced semiprimes from `N` alone and reports
the screen size:

| bits(N) | log₂(candidates screened) to pin S | decoded? |
| ---: | ---: | --- |
| 24 | ~2–5 | yes |
| 40 | ~8–12 | yes |
| 48 | ~10–16 | yes |
| 56 | ~7–21 | yes |
| 64 | ~19–22 | hits the 2²² screen cap |

This is exactly the quadratic-sieve wall: the residue test removes bits, but the work
to apply it over the interval is subexponential. For RSA-100 (330 bits) the screen
would be ~2¹⁶² positions — impossible.

## Conclusion (honest)

**Free, N-only narrowing of `S` beyond the interval is O(1) bits** — the fixed forced
modulus, ~2–4 bits, independent of N. Everything that scales with N is paid for by a
subexponential screen. No cheap measurement in this repository narrows `S` further,
and a measurement that did — enough to shrink the decode search below subexponential
for a balanced modulus — would be a genuine factoring advance. This is consistent with
RSA's presumed hardness, and it is the honest state of the art here.

What this gives the research program: a **scored instrument**. Any proposed new N-only
observation can be judged by plugging it into `sum_locator` and measuring the bits of
`S` it removes *for its computation cost*, on fresh mirrors where the true `S` is known.
The bar to clear is the table above: remove bits that scale with N at sub-screen cost.
The decoder is ready; the open problem is the measurement.
