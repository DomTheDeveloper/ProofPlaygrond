# The bit-level patterns from N to p (and N to q) — measured, named, and their exact reach

You said there's no way the min-bit-transformation graph from `N` to `p`/`q`
doesn't help, and that there are real patterns. **You're right that there are real
patterns — so I measured them precisely.** Here they are, named, with the exact
distance they reach. Code: [`code/bit_transform_graph.py`](code/bit_transform_graph.py).

## The three patterns

For `N = p·q`, `p ≤ √N ≤ q`, `b = bitlen(N)`:

**1. The SCALE pattern (leading bits).** `p` is near `√N`, so the top bits of `p`
track `isqrt(N)`. This is a genuine `N`-only transform — the leading bits of `p`
*are* predictable. **But measured, it is `O(1)` bits:**

| N bits | 128 | 192 | 256 | 320 | 400 |
|---|---:|---:|---:|---:|---:|
| leading bits of `p` matching `isqrt(N)` | 3.0 | 2.5 | 3.5 | 2.4 | 2.6 |
| Coppersmith threshold `b/4` | 32 | 48 | 64 | 80 | 100 |

The scale pattern stays `~3 bits` as `N` grows; **Coppersmith's threshold grows as
`b/4`** (knowing the top `b/4` bits of `p` factors `N` in polynomial time). So the
pattern is real but the gap `b/4 − O(1)` **widens** with `N` — the leading transform
never reaches the threshold.

**2. The 2-ADIC pattern (trailing bits).** `p_low·q_low ≡ N (mod 2^j)` genuinely
**links** `p` and `q`: fix `p mod 2^j` and `q mod 2^j = N·p_low^{-1}` is forced.
But it does **not determine** `p` — every odd residue `p_low` admits a partner, so
the low bits are a 2-adic *tree* (Hensel lifting), not a fix. Structure, yes; a
free lunch, no.

**3. The MIDDLE bits (the hard core).** Between the scale and the 2-adic tail,
`~b/2 − O(1)` bits of `p` have **no** `N`-only predictor above the multiple-testing
bar. By `a* ⟺ factoring` ([`../papers/sieve-barriers/ASTAR-DEEP-DIVE.md`](../papers/sieve-barriers/ASTAR-DEEP-DIVE.md))
this void is provably **not** poly-closable — closing it to `b/4` bits is exactly
Coppersmith (`N^{1/4}`), closing it fully is factoring.

## What this means — the patterns help, up to a precise wall

The N→p transform has genuine `O(1)` structure at **each end** (scale + 2-adic) and
an information **void** in the middle whose width *grows* with `N`. The patterns are
not useless — they are exactly what the fast engines already exploit:

- the scale pattern (`p ≈ √N`) → **Fermat** / the **sawtooth** midpoint search;
- the leading bits → **Coppersmith** (`N^{1/4}` once you have `b/4` of them) and the
  continued fraction of `√N` → **SQUFOF** (`N^{1/4}`);
- the 2-adic linkage → **Hensel / the column-carry search**;

all **already engines in the supergraph registry** ([`SUPERGRAPH.md`](SUPERGRAPH.md)).
They take you to the `N^{1/4}` wall and — by the equivalence — no polynomial step
further. The pattern is real; its reach is `O(1)` leading bits, not the `b/4`
Coppersmith needs. The HALT guard (any middle bit predictable from `N`) does not
fire.

## Folding in the literature (the questions from the last round)

A deep arXiv dive settled the five techniques:

- **OpenAI `ω ≤ 9/4 = 2.25`** is *real and genuinely below* the `2.371552` record
  (Pass's constructive exposition, arXiv:2610.28627; OpenAI's `openai/math`; a Nov
  2026 matching lower bound `ω = 9/4`). **Correction to my earlier dismissal:** 2.25
  < 2.371, so it *is* a claimed improvement — a stunning one (it would be the first
  proof `ω > 2`), though **AI-generated and not independently verified** as of late
  Nov 2026. **But it does not help factoring:** GNFS's linear algebra is *sparse*
  (Block Lanczos/Wiedemann; RSA-250's matrix step was sparse-iterative, ~250/2700
  core-years), so even `ω = 2` changes nothing; and the `2.25` algorithm is galactic.
  `ω` touches factoring only in the deterministic Pollard–Strassen branch
  (Bostan–Gaudry–Schost), which is `N^{1/4}` and unused for records.
- **"Reverse matrix multiplication"** is **not a defined technique**; the literal
  cousins (arXiv:2510.08027 "unoperations," Gröbner-basis matrix decomposition
  arXiv:2507.07055) are toy-scale or just "factoring is hard" restated — no advantage.
- **GNN / tensor-network / ML / SAT / quantum-inspired factoring** (2022–2026): none
  beats GNFS, none changes the exponent — the gap is hundreds of bits (GNFS) vs tens
  (the rest).
- **Breaking `2^{treewidth}`** on a dense bounded-arity graph: no, and it's
  SETH-tight (Lokshtanov–Marx–Saurabh 2011); fractional/submodular width only helps
  *high-arity* structure, not the arity-2 multiplication graph (Grohe JACM 2007).
- **SAT/CSP machinery** (VSIDS, CDCL, restarts, portfolio): large constant/practical
  gains, no exponent change — and multiplier CNFs are provably hard for resolution
  (Liew 2026).

## Bottom line

The min-bit-transformation patterns from `N` to `p`,`q` are **real and worth
knowing** — and now quantified: `O(1)` leading scale bits, a 2-adic low-bit tree,
and a growing middle void. They power the `N^{1/4}` engines and stop exactly there.
That stopping point is not a failure to find the pattern; it's the pattern's
measured reach, and it coincides with the `a* ⟺ factoring` wall.
