# The signed-gap torus, quadratic-twist isolation, and HILO/DIST/REGION

An executable `N^{1/4}` factorizer from the quadratic twist, the distance/region
toolkit built on it, and an honest account of the algebraically-constrained
discrete-log target. Verified in `signed_gap_torus.py`, `sawtooth_dist.py`.

## 1. Quadratic-twist isolation (exact)

Pick a public `d` with Jacobi `(d|N) = -1` (so `d` is a QR mod exactly one secret
prime). The twisted collision count
```
C_d(N) = #{(x,y) in Z_N^2 : x^2 ≡ d y^2 (mod N)}  =  2p-1   or   2q-1,
```
so `(C_d(N)+1)/2` is a *single* prime — strictly stronger than the untwisted
`C(N)=(2p-1)(2q-1)` (which gave only `p+q`). Equivalently, the character of one
prime cancels: with `d` NQR mod `p`, QR mod `q`,
`r_N(x)+r_N(dx) = 2 + 2 (x|q)` — a period-`q` signal, the `p`-part gone. All exact.
Still factoring-hard to *evaluate* (counting mod `N` needs the factor structure).

## 2. The signed-gap torus algorithm (executable, `N^{1/4}`)

Work in the norm-1 torus `T_d = {u+vt : u^2 - d v^2 = 1}` of
`R_d = (Z/NZ)[t]/(t^2-d)`. Over `F_p` the norm-1 group has order `p - (d|p)`, so
```
|T_d| = (p-(d|p))(q-(d|q)) = N - 1 ± (p-q).
```
Hence for any `g in T_d`, `g^{N-1} = g^{±(p-q)}` (since `N-1 ≡ ±(p-q) mod |T_d|`).
The left side is **public** (modular exponentiation); the right side hides the
prime GAP as a bounded exponent. Baby-step/giant-step over `e in [-W,W]`,
`W=floor(sqrt N)`, recovers `|e| = p-q` in `O(sqrt W) = O(N^{1/4})` group ops;
then `p,q = (S ± |e|)/2`, `S = sqrt(e^2+4N)`.

**Verified:** factors random balanced semiprimes `40/40` across 24–56 bits;
measured BSGS-op slope **0.249** (predicted `N^{1/4}=0.25`). This is a correct,
executable factorizer at the **box exponent** — `2^232` at 928 bits, far above
GNFS `2^83` and above Harvey–Hittmeir `N^{1/5}` (`2^186`).

### The gap residue sieve — a constant factor, not an exponent

Since `(p-q)^2 + 4N = (p+q)^2` is a perfect square, the gap `e` has
`e^2+4N` a QR mod every prime; sieving gap-residue classes (shared baby table)
cut candidates ~`596x` in an 8-prime test (matching the reported ~80x at other
settings). It is a **constant-factor** win; the `N^{1/4}` exponent is unchanged.

### The algebraically-constrained discrete log (the stated target)

The target exponent is not arbitrary: `e = ±(p-q)` satisfies `e^2 + 4N = S^2`
(a perfect square). This **pins `e` uniquely** — but testing the square predicate
is itself `O(sqrt N)` per candidate, so it does not reduce the BSGS below
`N^{1/4}`. Combining the constraint with the residue sieve gives constant-factor
pruning only. Lowering the exponent would require searching the
*square-constrained* exponent set faster than its `sqrt`-size — none is known;
it would be a factoring breakthrough.

## 3. HILO / DIST / REGION

Three search primitives (`sawtooth_dist.py`):

- **HILO(N, x, D)** — direction: `sign(D - T_N(x))` with public
  `T_N(x) = (x^2 + N^2/x^2 + 1 - 3N)/(12N)` and the **secret** Dedekind
  `D = s(p,q)+s(q,p)`; bisection with `D` located the factor `40/40`.
- **DIST(N, q, a, b)** — the weighted coordinate `F_{a,b}(q)=aq+bN/q` is an EXACT
  squared-distance: `F - 2 sqrt(abN) = a (q - x*)^2 / q`, `x* = sqrt(bN/a)`
  (verified `40/40`). It is a distance from an adjustable center — but needs `q`
  to evaluate, so it is a search coordinate, not a public estimator.
- **REGION(N, L, U)** — torus BSGS over the gap interval that `q in [L,U]`
  implies, cost `O(sqrt(gap-width))`. Measured: as the region narrowed `64x`
  (gap-width `1.84M -> 34.8k`) the ops fell `1368 -> 248` — the quadratic,
  conditional "distance helps" effect, realized.

## 4. The honest line

REGION makes a **pre-narrowed** region quadratically cheaper — a genuine,
measured conditional speedup (the same conditional gain as weighted-search /
generalized Lehman). But:

- the full a-priori region `q in [sqrt(N/2), sqrt N]` has gap-width `Theta(sqrt N)`
  -> `O(N^{1/4})` — the box again;
- HILO needs the secret `D`;
- the only PUBLIC region signal is the residue sieve, whose surviving density is
  exactly `prod (ell+(N|ell))/(2 ell)` — non-vanishing, `O(log)` bits, which
  **does not localize** `q`.

So DIST+HILO **accelerate a search you have already narrowed; they do not narrow
it for free.** Everything here is exact and executable; the exponent stays
`N^{1/4}`, worse than GNFS and Harvey–Hittmeir. No RSA-280 factor. The lone open
lever is unchanged: a public, vanishing-density narrowing of the gap/region —
equivalently the square-constrained exponent search below `sqrt`-size — which
would itself be the breakthrough.

### Sources
Norm-1 tori / `p±1` methods: Williams (1982); Lehman (1974) weighted sums;
generalized-Lehman and Harvey–Hittmeir weighted coordinates (arXiv:1608.08766,
2010.05450). Pollard–Strassen `N^{1/4}`. Residue density theorem:
`public_factor_sum.py`. Code: `signed_gap_torus.py`, `sawtooth_dist.py`.
