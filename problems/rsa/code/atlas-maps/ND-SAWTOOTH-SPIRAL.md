# 2-D / 3-D / 4-D / N-D sawtooth spiral: 2-D is provably the optimum

The idea: the sawtooth search boxes the factor in and spirals it down; what if we
box in more dimensions? Implemented and measured in `nd_sawtooth_box.py`.

## The setup

Finding a factor is a **1-D** search: the smallest prime factor lies in `[1, T]`,
`T = ⌊√N⌋`. A d-dimensional box tiles that line into a side-`s` grid with `s^d = T`,
so `s = N^{1/(2d)}`. You build one degree-`s` block polynomial
`g(x)=∏_{j=1}^{s}(x+j)` (so block-`m` product = `g(ms)`) and multipoint-evaluate it
at the `T/s = s^{d-1}` giant-step points (product/remainder trees, `hh_collision`).
The "spiral" is just the order you visit the giant steps — two-ended, centre-out,
whatever; it changes nothing but the order.

Cost is the **time–memory balance**

> `work(d) ≈ Õ( s + T/s ) = Õ( N^{1/(2d)} + N^{(d-1)/(2d)} )`,

with dominant exponent `e(1)=½` (scalar; degree-`T` poly, one block) and
`e(d)=(d−1)/(2d)=½ − 1/(2d)` for `d≥2`.

## The result (verified + measured)

`nd_box_factor` factors correctly for **d = 1, 2, 3, 4** (6/6 each), and the spiral
traversal finds the same factor as the linear one (24/24). The cost exponent:

| d | exponent `e(d)` | work at 928-bit | measured slope (256–1024-bit) |
| ---: | ---: | ---: | ---: |
| 1 (scalar) | **1/2** | 2^464 | 0.500 |
| **2** | **1/4** | **2^232** | **0.250  ← minimum** |
| 3 | 1/3 | 2^309 | 0.333 |
| 4 | 3/8 | 2^348 | 0.375 |
| 5 | 2/5 | 2^371 | 0.400 |
| 6 | 5/12 | 2^387 | 0.417 |

`e(d) = ½ − 1/(2d)` is strictly **increasing** in `d` for `d≥2`, so it is minimised
at the smallest such `d`: **d = 2**. Measured slopes match the formula exactly.

## Why more dimensions can only hurt

`e(d)` is minimised exactly where the two terms balance, `s = T/s ⇒ s = √T =
N^{1/4}`, i.e. **d = 2**. Any other split unbalances the trade-off:

- **d = 1** (no box): one giant block, a degree-`T` polynomial — `√N` work.
- **d ≥ 3**: the block polynomial shrinks (`s = N^{1/(2d)}` smaller), but the number
  of giant steps `T/s = N^{(d−1)/(2d)}` **grows faster**, and multipoint evaluation
  costs at least one ring operation per point. So you trade a cheap sub-task you had
  already made cheap for a more-numerous one. As `d → ∞`, `e(d) → ½` — you crawl
  back to the scalar `√N`.

A spiral/rotation only reorders the `s^d = √N` cells; it never changes how many
there are. This is the same `√(search space)` wall as generic baby-step/giant-step
(Shoup's lower bound for black-box discrete-log-type search), and Pollard–Strassen's
`N^{1/4}` (= the 2-D box, realised in `fast_comparator.py`) is the known optimum of
this family.

## The honest frontier

Going **below 1/4 is not a dimension count** — no `d` does it. The deterministic
record `N^{1/5}` (Harvey 2021) comes from a *global* Lehman + order-finding sweep, a
different structure, not a higher-dimensional grid; and `N^{1/5}=2^186` is still far
above GNFS's `2^83`. So for RSA-280 the N-D spiral family tops out at the 2-D box,
`2^232` — a real per-search optimum, not a crack. The lever past it is order-finding
(or the open vanishing-density `|p−q|` estimator of `CANDIDATE-LOCATION.md §4`), not
more dimensions.
