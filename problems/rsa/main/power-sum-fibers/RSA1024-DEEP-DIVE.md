# RSA-1024 deep dive: the sieve is a constant factor on a 10^150 wall

Fresh 1024-bit semiprimes, exact midpoint ranks (no enumeration). Reproduced by
[`code/atlas-maps/rsa1024_deep_dive.py`](../../code/atlas-maps/rsa1024_deep_dive.py).

## Standard RSA-1024 — the search is hopeless, sieve or not

Median number of candidates through the true midpoint `M=(p+q)/2`, exact from the
known factors:

| generator | inputs | plain Fermat | mod-144 sieve | mod-5040 sieve |
|---|---:|---:|---:|---:|
| standard RSA keys | 256 | 4.8×10¹⁵¹ | 3.0×10¹⁵⁰ | 7.1×10¹⁴⁹ |
| independent primes | 64 | 5.8×10¹⁵¹ | 4.1×10¹⁵⁰ | 8.8×10¹⁴⁹ |

Survivor densities: mod-144 ≈ **0.083**, mod-5040 ≈ **0.017** — a **~12× / ~60×**
constant speedup. On a search that needs `~10^150` square tests, that is no help
at all: `10^149` is still astronomically infeasible. This matches the study's
order of magnitude (its medians `9.6×10¹⁵⁰ → 6.7×10¹⁴⁹ → 1.6×10¹⁴⁹`); the sieve
only ever moves the exponent of 10 by one.

## Where it changes an outcome: only when the witness is already near √N

Planted-gap controls, 512 square tests budget, "solved" = survivors through `M`
≤ budget:

| planted `|p−q|` | median raw rank | plain solved | mod-144 | mod-5040 |
|---|---:|---:|---:|---:|
| 240 bits | 0 | 16/16 | 16/16 | 16/16 |
| 256 bits | 0 | 16/16 | 16/16 | 16/16 |
| **264 bits** | 1.3×10⁴ | **0/16** | some | **16/16** |
| 280 bits | 5.8×10¹³ | 0/16 | 0/16 | 0/16 |

The **264-bit crossover** and the **280-bit wall** both reproduce: once the gap
crosses ~264 bits the midpoint leaves the budget, and the denser sieve (more
primes) solves more only because it thins an already-reachable neighbourhood. This
is governed exactly by the refined identity

```
M − √N  =  (p−q)² / (4(M+√N)),
```

so the distance to √N grows **quadratically** in the gap — `2^{480}` steps at a
280-bit gap, `~10^150` at the balanced `√N`-sized gap of real keys.

## Verdict

At 1024 bits the picture is identical to every smaller scale: the residue sieve is
a bounded constant-factor speedup on a search whose length is set by `(p−q)²`, and
real balanced keys sit `Θ(√N)` beyond any budget. The sieve helps exactly where
the witness is already near `√N` (small gap) — "faster processing of a reachable
region," never a way to find a productive interval from `N`. The barrier holds at
RSA-1024, consistent with `a*`⟺factoring.
