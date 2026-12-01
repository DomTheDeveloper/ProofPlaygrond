# Candidate location and the higher/lower comparator: where the wall is

This note records what the sawtooth higher/lower (hilo) comparators cost, what
the cheap exact conditions on the factor sum can and cannot do as *candidate
locators*, and an honestly-tagged brainstorm of new directions. It is paired
with [`code/locator_score.py`](code/locator_score.py), a measurement instrument
that scores any N-only locator on one bar: **does the selection pay for itself?**

Everything here is calibrated to that bar. None of it factors a hard input, and
none of it beats the known frontier; the point is to say precisely where the
frontier is and which ideas move within it versus across it.

## 1. The most efficient hilo we have, and the wall

The binary search needs only `O(log N)` turns ([FORMULAS.md §22](FORMULAS.md)),
so the cost of **one** hilo evaluation is the whole difficulty.

| Comparator | Mechanism | Exact? | Cost from N alone |
| --- | --- | :--: | --- |
| Cofactor threshold (`hilo_fast`) | `p>R ⟺ q ≤ ⌊(N−1)/R⌋`, product-tree/Pollard–Strassen | yes | **Õ(N^{1/4})** (best); scalar trial Õ(√N) |
| Sum-sign identity | `Rs−(R²+N)=(p−R)(R−q)`, `s=p+q` | yes | **O(1) given `s`**; computing `s=σ(N)−N−1` is ~O(√N) |
| Weighted-hyperbola σ-jump | `σ(N)=A(N)−A(N−1)` | yes | O(√N) quotient blocks |
| Hurwitz class-number (Sawtooth III) | `Σ_{t²<4N} H(4N−t²) = 2(N+p)` | yes | Θ(√N) class numbers |
| Character-parity bit (regulator) | `1_{p∈I} ≡ odd(I) − Σ_{n∈I}(4N/n) (mod 2)` | yes | Θ(|I|) Kronecker, Õ(√|I|) via product tree |
| Regulator / L-value | `hR=√d·L(1,χ_D)` | yes | needs L-width `< 1/√d ≈ 2^{−1024}` — infeasible |
| Index/theta/idempotent/Bernoulli | σ re-encodings | yes | Θ(N^{3/4}) or Θ(N·log) — infeasible |
| Fermat / wheel / BSGS, LLL/Hiary, residue lines | difference-of-squares, lattice windows | on hit/exhaustion or in a certified window | O(budget), ~N^{1/4} windows to cover |
| Tip / ratio / ML predictors | learned or geometric guess | **no (heuristic)** | cheap; single-turn 65–99%, decays over turns |

**The wall.** The cheapest *exact* comparator (cofactor, Õ(N^{1/4})) costs
exactly what finding the smallest factor costs — so a genuinely cheap exact
*total* comparator **is** a factoring breakthrough; it is not hiding in a
cleverer formula. Every exact "readout of `p+q`" in the catalogue reduces to
`σ(N)`, a class-number sum, or an L-value whose fast evaluation is itself
equivalent to factoring. The catalogue marks a fast general comparator as
`NotImplementedError` ("no such implementation in the audited record").

**Why cheap modular data cannot be a locator.** The index-map paper proves a
unit product mod `m` has exactly `φ(m)` ordered factor-residue decompositions,
and all Dirichlet characters together carry only `N mod m`. A *sum* `s` suffices
(`p,q=(s±√(s²−4N))/2`); a character value does not. Counting or selecting a
modular survivor supplies a candidate — it does not establish a direction.

## 2. What the cheap exact conditions do as locators (measured)

`locator_score.py` scores the two cheapest exact necessary conditions on `S`
over a sum window, on fresh semiprimes (balanced → skewed), with factors known
only as ground truth:

- **residue**: `S²−4N` a square mod each small prime `ℓ∤N` (compatible residues
  number `(ℓ+legendre(N,ℓ))/2` per prime — the atlas count);
- **congruence**: `a^S ≡ a^{N+1} (mod N)` ([FORMULAS.md §10](FORMULAS.md)).

Measured (recorded run, `code/locator_score.py`):

- The **residue sieve is a ~575–1700× _constant-factor_ filter** — its density
  (~0.6–1.7×10⁻³) does not shrink with N. Survivors therefore scale with the
  window: within a small window it leaves a handful; over the skewed-input
  window (tens of thousands of candidates) it leaves tens.
- **It pays for itself as a pre-filter**: it removes ~99.9% of candidates with a
  few small-modulus tests, so the expensive per-candidate test (a modexp, or the
  exact `S²−4N` square test) runs on a handful, not thousands (e.g. 3,635
  modexps saved for 10 run at 37 bits).
- The **congruence is a near-exact locator** *within an enumerated window*: it
  isolates the true `S` to one survivor. But it gives **no direction** without
  enumeration/BSGS — it is a filter, not a comparator.
- For **skewed inputs** the window that must contain `S` is ~√N wide; the
  constant-factor filter leaves ~(window × density) survivors, so there is **no
  cheap isolation**. Balanced-close inputs resolve instantly only because `S` is
  within O(1) of `2√N` — i.e. they are Fermat-easy, not the hard case.

Net: this is measurable **constant-factor** candidate-location, useful as a
pre-filter ahead of any expensive per-candidate test. It does **not** cross the
N^{1/4} wall and is **not** a step toward RSA-280's asymptotics.

## 3. New-hilo brainstorm, honestly tagged

1. **Residue-sieved congruence/BSGS locator** — exact; cost `√(interval/density)`.
   Constant-factor win over plain BSGS; still √N, worse than the N^{1/4}
   cofactor. *Worth it only as the pre-filter above.*
2. **Stdlib character-parity bit** — exact single location bit, verified here
   (24,346 checks, 0 mismatches; binary-searches `p` in `⌈log₂⌉` bits). Elegant,
   but Θ(√N) per bit (Õ(N^{1/4}) with a product tree) — same wall.
3. **Hurwitz `U(N)=2(N+p)`** — an exact closed form for `p`; computing the
   class-number sum is Θ(√N) and morally equals factoring. *No shortcut known.*
4. **Approximate-`s` hyperbola sign** — would be a cheap comparator, but `ŝ=2√N`
   gives `−(R−√N)² ≤ 0` (useless); it needs a **gap estimate**, which is the
   unknown. *This is the real open lever: a genuine N-only `s`/gap estimator.*
5. **Multi-base congruence to pin `S mod ord`** — needs `ord_N(a)`, i.e.
   factoring. *Dead end.*

## 4. What would be real progress (the bar to beat)

A cheap **N-only locator that isolates the true `S` within affordable reach of a
window it does not know a priori**, with evidence the selection pays for itself
on fresh inputs of increasing size — i.e. a filter whose density *vanishes* with
N, or a genuine `s`/gap estimator feeding the exact sum-sign test. Nothing here
achieves that; the residue+congruence filter is constant-factor by construction
(its density is a fixed product over primes). `locator_score.py` is the harness
to score the next candidate against this bar.
