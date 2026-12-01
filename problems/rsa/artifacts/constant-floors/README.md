# Constant-floor explorer: extending the 0-through-32 spectrum

[Paper](../../papers/constant-floors/paper.pdf) · [Verifier](../../papers/constant-floors/verify.py) · [Explorer](../../code/atlas-maps/constant_floor_explorer.py) · [Output](explorer-output.json)

This extends *The Missing Two and the Last Constant Floor* in three directions, using the
paper's own exact certifier (`constant_floor`, `maximum_constant_floor` from `verify.py`),
and then feeds the family back into the atlas.

## 1. Explicit witnesses for the whole spectrum

The paper exhibits constant floors `2` and `32`; it proves every value `0..32` occurs at
`R=2` but does not list them. The explorer finds the smallest-height single rational square
`((a p + b q)/c)² / pq` for each floor:

| floor | witness `(a,b,c)` | floor | witness `(a,b,c)` |
|---:|---|---:|---|
| 0 | (0,1,1) | … | … |
| 1 | (1,0,1) | 16 | (15,22,9) |
| 2 | (1,2,2) | 20 | (13,19,7) |
| 4 | (1,1,1) | 24 | (2,3,1) |
| 8 | (1,2,1) | 28 | (29,41,13) |
| 12 | (3,4,2) | 31 | (40,56,17) |
| 15 | (3,5,2) | 32 | (157,222,66) |

All 33 floors `0..32` are realized and `33` is impossible (both machine-checked). The full
table is in [`explorer-output.json`](explorer-output.json).

## 2. Balance dependence

The maximum constant floor `⌊4√R/(√R−1)²⌋` is **32** at `R=2`, **3** at `R=9`, and **1152**
in the near-balanced RSA regime `R=9/8`. So the closer the primes, the larger the constant-floor
spectrum — and the explorer lists witnesses across that range too.

## 3. The cube examples, classified

The forms proposed as candidates are classified exactly:

| form | homogeneous degree | behaviour |
|---|---:|---|
| `(p³+q³)/(pq)` | **1** | grows with the primes; **not** a fixed test (value ≈ `q·(r²+1/r)`) |
| `(p³+q³+2pq)/(p²q²)` | **−1** | shrinks to 0; not scale-free |
| `(p³+q³)/(pq(p+q)) = (p²−pq+q²)/pq` | 0 | **constant floor 1** |
| `(p⁴+q⁴)/(p²q²) = r²+1/r²` | 0 | **varies** over the band → factor-gated |
| `(p²+q²)²/(p²q²) = (r+1/r)²` | 0 | **varies** → factor-gated |

A form is a fixed test only if it is **degree-0 homogeneous** (numerator and denominator the
same degree in `p,q`), i.e. a function of `r = p/q` alone. Cube-over-`pq` is degree 1, so it
is not in the family at all.

## 4. What this means for the atlas (the honest verdict)

A degree-0 form is a function of `r = p/q`, and `r` is exactly the factoring secret. So of the
forms classified here:

- the **constant-floor** ones are `N`-independent (the same value on both sides of the midpoint)
  — **zero** locating information;
- the **varying** ones need `r = p/q` to evaluate — **factor-gated**, not computable from `N`.

**Forms computable from `N` that eliminate a candidate the Fermat filter accepts: 0.** The only
`N`-computable residue content of the entire family is `N mod 576`, which reproduces the `mod-144`
midpoint classes — exactly the standard Fermat square filter. Extending the family (more squares,
higher balance, higher-degree ratios) enlarges the **catalog**, not the factoring power.

This is reflected in the atlas (`atlas/data.json`, regenerated): the three representative forms
`floor((p²+q²)/pq)=2`, `floor((2p+3q)²/pq)=24`, `floor((157p+222q)²/(66²pq))=32` are added as
**gated** quantities (they need `p,q`), each **constant across every sample**, and a
`constant-floor spectrum` pattern records the family with `exposes_if_known: nothing`. The
leakage search still flags nothing and the crossing audit still reports **0 poly `N→(p,q)`
crossings survive**.

Reproduce:

~~~sh
python3 papers/constant-floors/verify.py          # baseline spectrum + arithmetic
python3 code/atlas-maps/constant_floor_explorer.py # this extension
python3 code/atlas-maps/atlas_framework.py --export # regenerate atlas/data.json
~~~
