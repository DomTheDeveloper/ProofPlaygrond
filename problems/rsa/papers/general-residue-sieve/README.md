# The general residue sieve theorem

Dom the Developer · 3 December 2026

For every integer $N\ge2$ and every finite list of residues, a streaming algorithm returns a proper divisor exactly when at least one residue has a proper gcd with $N$. It uses one terminal gcd, at most one modular multiplication per retained input and constant storage for the accumulator. Generating those inputs determines how much work it takes to find a factor from $N$ alone.

| Read | Reproduce |
|---|---|
| [The general residue sieve theorem (PDF)](paper.pdf) · [TeX](paper.tex) | [Solvers, data and experiments](research/README.md) |
| [Signed projections and finite-field towers (PDF)](addendum.pdf) · [TeX](addendum.tex) | [Lean proof scope and replay commands](lean/FORMAL.md) |
| [Signed search theorem](research/signed_projection_theorem.md) · [Density bound](research/signed_density.md) | [Constructed cases](research/signed_fixtures.json) · [Matched ordinary controls](research/signed_matched_controls.json) |

## What scales

The complete deterministic block search splits every composite, including a prime power, and recognizes a prime at full width. Its width is $\lceil\sqrt{\lfloor\sqrt N\rfloor}\rceil$. The work bound is the classical Pollard–Strassen fourth-root bound, up to logarithmic factors. For distinct odd prime factors $p<q$, a split gives the green point $((p+q)/2,(q-p)/2)$ and the orange point with the coordinates exchanged.

The randomized signed search has an expected polynomial bit-cost guarantee when at least one of the four choices from $p\pm1$ and $q\pm1$ has a smaller order which, divided by the gcd of the two orders, is polynomial in the bit length.

| Fixed signed projection, width cap 256 | Factor recovered |
|---|---|
| Five constructed products, one at each of 512, 1,024, 2,048, 4,096 and 8,192 bits | 5/5 |
| Nine ordinary generated products at the same bit sizes | 0/9 |

Both cohorts used $D=-1$ and the same seed rule. The constructed 8,192-bit product split at width 128 in 2.984 seconds, excluding fixture generation. For the nine ordinary products an independent check using the labels after the solver finished confirmed that all 3,136,518 tested coordinate differences missed. The [density estimate](research/signed_density.md) explains why a small sufficient width parameter becomes rare among uniformly sampled balanced prime pairs. Individual early collisions remain possible.

## Reproduction

Run the checksum check from this directory. The numerical examples use Python 3.12 and python-flint 0.9.0. The Lean guide gives the compiler and mathlib revisions.

```sh
sha256sum -c SHA256SUMS
cd research
python -m pip install python-flint==0.9.0
python verify_general.py
python signed_fixtures.py --verify
python signed_matched_controls.py
```

## Paths forward

A general polynomial-time result would follow from an algorithm that generates separating residues in polynomial bit time on every composite. For the signed construction, the density theorem identifies a concrete population on which to test new projections. These are balanced prime products for which every gcd among the four shifted pairs is small.
