# Advancing the sawtooth `hilo` comparator: what moves, and the hard wall

Sawtooth binary search needs only `O(log N)` turns; the entire cost is one `hilo`
turn — "is the larger prime `p > R`?", equivalently "does `N` have a factor
`≤ ⌊(N−1)/R⌋`?" This note reports (1) a real speedup we **built**, and (2) a
sourced, honest account of why a cheaper turn, or a GNFS hybrid, does not exist for
a balanced modulus — from two deep-research passes.

## 1. Built: the fast Õ(N^{1/4}) comparator (`fast_comparator.py`)

`CANDIDATE-LOCATION.md` lists the cofactor comparator's best cost as **Õ(N^{1/4})**,
but no code realized it: `sawtooth_search.py` uses a segmented-sieve gcd (scalar,
Õ(√N)), and `candidate_extraction_demo.mitm_pollard_strassen` is also scalar —
`L=N^{1/4}` blocks × `L` mults/block = `L²=√N` multiplications (measured slope
**0.482**, i.e. `√N`).

`fast_comparator.fast_pollard_strassen` realizes the fast version: block-`i`
product `{iL+1..iL+L} = g(iL)` for `g(x)=∏_{j=1}^{L}(x+j)`, so build `g` once and
**multipoint-evaluate** it at the `N^{1/4}` giant steps via the product/remainder
trees in `hh_collision` (`_product_tree`/`_evaluate`, Kronecker-packed `_mul`).
That is **Õ(L)=Õ(N^{1/4}) ring multiplications**, not `√N` — a genuine quadratic
drop in the multiplication exponent (Pollard–Strassen 1976; Bostan–Gaudry–Schost,
*SIAM J. Comput.* 2007; Costa–Harvey, arXiv:1201.2116). Verified: factors + exact
`hilo` correct on **40/40** semiprimes to 56-bit. (Pure-Python poly constants push
the *wall-time* crossover past small N; the win is the exponent `0.5 → 0.25`.)

This is the real, bankable advance: the best **exact** `hilo` the repo had
specified, now implemented. It is still **2^232** at 928 bits — a per-turn speedup,
not a crack of RSA-280.

## 2. Can one turn go below Õ(N^{1/4})? (research pass A)

**No known partial comparator beats ~N^{1/5}, and that would be a world record.**
The pivot fact (both directions): an exact comparator costing `C` yields
*deterministic factoring* in `Õ(C)` via the `log N`-turn search — so the comparator
is pinned to the deterministic factoring record from both sides.

- **The exponent ladder is global, not a cheaper per-cut test.** N^{1/4}
  (Pollard–Strassen) → N^{1/4−o(1)} (Hittmeir, arXiv:1608.08766) → **N^{2/9}**
  (Hittmeir, arXiv:2006.16729) → **N^{1/5}** (Harvey, arXiv:2010.05450, *Math.
  Comp.* 2021; rank-3-lattice variant Gao–Feng–Hu–Pan, arXiv:2512.19076). But 2/9
  and 1/5 come from **one global Lehman + order-finding sweep** over the whole
  candidate set (Harvey's "square-root speedup over the entire search space"); they
  are **not localizable to a single narrow `hilo` query** — per-query, locating a
  factor in a width-`w` interval is still `Õ(√w)`. So they give no faster single
  turn, and even `N^{1/5}=2^186 ≫` GNFS's `2^83`.
- **Every exact `p+q` readout is factoring-equivalent.** `σ(N)=N+1+(p+q)` is
  randomized-poly-equivalent to factoring (Bach–Miller–Shallit, *SIAM J. Comput.*
  1986); `h(−4N)` / `L(1,χ_{−4N})` via Shanks BSGS cost `N^{1/4}` (`N^{1/5}` under
  GRH) and the 2-rank reveals the factorization; even a single *abundance bit* is
  factoring-complete (Shunia 2026, reported by the pass). Realizing such an oracle
  is itself factoring-hard (Dąbrowski–Pomykała–Shparlinski, arXiv:1912.00345: the
  only known realization is to factor first via Harvey's `N^{1/5}`).
- **Amortization across the nested cuts buys only `log N`.** The thresholds
  `C_i=⌊(N−1)/R_i⌋ → √N`; per-turn `Õ(√C_i)` is a geometric series **dominated by
  the balance cut `Õ(N^{1/4})`**, so even independent turns total `Θ(N^{1/4})`. A
  "moving product tree" fails because the evaluation *points move* — `Ω(n)` lower
  bound for changing points (Tate, *Dynamic Algebraic Algorithms*, SODA 1994).

## 3. Combine with GNFS? (research pass B)

**They do not compose for a single 928-bit modulus** — GNFS is `2^83`, the
comparator `2^232`, and neither feeds the other.

- **The one real touchpoint is ECM cofactorization inside GNFS.** Relation
  collection leaves 72–111-bit cofactors (RSA-240: `lpb` `2^36`/`2^37`) that must be
  split; CADO-NFS does it with ECM/P±1/SQUFOF (Bouvier–Imbert, eprint 2018/669),
  ~15–22% of sieving. A faster small-integer factorizer helps **there** — but it's a
  constant-factor engineering win inside the `L[1/3]` exponent, and the right engine
  is ECM (sub-exponential *in the small factor*), not an `Õ(N^{1/4})` comparator,
  which is strictly dominated for a 70-bit cofactor.
- **No GNFS stage consumes partial knowledge of `p`.** Polynomial selection,
  sieving and linear algebra never reference `p`; the only lattice method that uses
  high bits of `p` is Coppersmith's, which needs ~**half** of them (and then you've
  already factored). Getting those ~232 bits from the comparator costs `≈2^232` —
  no intermediate regime helps.
- **Amortizing hybrids need a population, not one key.** Batch NFS
  (Bernstein–Lange, eprint 2014/921: `L^{1.704}`/key over `L^{0.5}` keys vs
  `L^{1.976}` single) and Coppersmith's factorization factory share precomputation
  across many `N`; a single RSA-280 gets nothing.

## Bottom line

The advance is real and now in the repo: the **fast Õ(N^{1/4}) exact comparator**
(`fast_comparator.py`), a quadratic improvement over the repo's scalar `√N`
comparators and the deterministic factoring record. Below `N^{1/4}` *per turn* is,
provably in both directions, a **factoring breakthrough**; the only sub-`N^{1/4}`
deterministic exponent (`N^{1/5}`) is a global sweep that is not a localizable
comparator and is still `2^186 ≫` GNFS `2^83`; and `hilo` does not compose with
GNFS beyond ECM cofactorization (constant factor). So the honest ranking is
unchanged — **GNFS remains the route to `p`** — and the genuinely open,
theorem-shaped lever is the one our own program already named (`CANDIDATE-LOCATION.md`
§4): a cheap `N`-only estimator of the gap `|p−q|` / sum `s` whose filter density
*vanishes* with `N`. None is known, and one would itself be the breakthrough.

### Sources
Pollard–Strassen; Bostan–Gaudry–Schost, *SIAM J. Comput.* 2007; Costa–Harvey
arXiv:1201.2116; Hittmeir arXiv:1608.08766, arXiv:2006.16729; Harvey arXiv:2010.05450;
Gao–Feng–Hu–Pan arXiv:2512.19076; Bach–Miller–Shallit *SIAM J. Comput.* 1986;
Morain–Renault–Smith arXiv:1802.08444; Dąbrowski–Pomykała–Shparlinski arXiv:1912.00345;
Maurer, *Comput. Complexity* 1995; Tate, SODA 1994; Boudot et al. eprint 2020/697;
Bouvier–Imbert eprint 2018/669; Bai–Thomé–Zimmermann eprint 2012/369; Bernstein–Lange
eprint 2014/921; Coppersmith EUROCRYPT'96 / *J. Cryptology* 1993. (2025–2026 preprints
relayed by the research passes are recent and not independently verified here; the core
results above are standard.)
