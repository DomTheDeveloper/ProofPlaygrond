# Attempt to build the conditional 1/6 route — and what it actually costs

"Attempt to build it." I did. Verified by
[`code/atlas-maps/hh_implicit_route.py`](../../code/atlas-maps/hh_implicit_route.py).

## Finding 1: the implicit forced-set handling is already realized

Measuring the existing solver's cost decomposition across N (factor sizes 14–24 bits):

| N bits | cells | explicit axis list | baby_entries | giants |
|---|---:|---:|---:|---:|
| 28 | 284 | 2 032 | 91 | 284 |
| 36 | 1 149 | 21 218 | 322 | 1 144 |
| 44 | 3 995 | 176 053 | 986 | 3 995 |
| 47 | 6 906 | 458 181 | 1 610 | 6 906 |
| **exponent** | **N^0.236** | **N^0.401** | **N^0.212** | **N^0.236** |

The **explicit forced-set list grows as `N^{2/5}`**, but the solver's **realized
collision work (baby entries, giants) grows only as `N^{1/5}`** — the order-guard
already handles the forced set *implicitly*, never paying the `N^{2/5}` listing.
So the piece the `1/6` route needed is already present.

## Finding 2: no parameterization beats N^{1/5} with coverage intact

The genuine attempt — sweep the covering parameters and fit the realized work
`W = cells + baby_entries + giants`:

| configuration | fitted `W ~ N^?` | coverage |
|---|---:|:--:|
| m=1, m0=N^{1/5} (default) | 0.236 | ✓ |
| m=5, m0=N^{1/5} | **0.228** (best) | ✓ |
| m=1, m0=N^{1/6} | 0.235 | ✓ |
| m=1, m0=N^{1/4} | 0.288 | ✓ |
| m=1, m0=N^{1/7} | −0.26 | **✗ (fails to factor)** |

Every configuration that **keeps coverage** fits `W ~ N^{0.23}` or worse — at or
above `1/5`. The one configuration whose numbers dipped below (m0=N^{1/7}) **lost
coverage** (it stopped recovering the factor); the coverage check caught it and it
is discarded. Pushing m0 smaller to shrink the cell count simply breaks the cover.
The HALT guard (flag any sub-0.18 exponent *with* coverage) did not fire.

## Why it stops exactly here

Cells (`~N^{1/5}`) and the realized collision (`~N^{1/5}`) are **balanced** at the
κ=1/5 optimum. Lowering the exponent needs **both** below `N^{1/5}` at once. The
collision is already `√`-compressed (order-guard); the cells are incompressible —
distinct rows number `Θ(N^{1/5})` ([`BARRIER-FRONTIER.md`](BARRIER-FRONTIER.md)) —
and shrinking the family breaks coverage (measured). So the `1/6` route is **not
realized by any reparameterization**; it would require a genuinely new idea that
covers with sub-`Θ(N^{1/5})` *distinct* cells, which nothing here provides, and
which `a*`⟺factoring forbids from ever reaching poly.

**Outcome:** the attempt confirms the barrier rather than crossing it. `2^{b/5}`
stays exponential. The honest residue is exactly the open question from
[`BARRIER-FRONTIER.md`](BARRIER-FRONTIER.md), now with an empirical "not via
reparameterization" attached.
