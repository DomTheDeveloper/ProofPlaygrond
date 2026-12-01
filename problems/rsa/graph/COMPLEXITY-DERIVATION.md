# Theoretical time complexity of the combined supergraph — derived from first principles

Goal: by **math alone**, what exponent does the amalgamated graph achieve under
*correct* domain reduction, graph collapse, and path-killing? Then compare to the
implementation. No hand-waving; every move gets a cost and a shrinkage factor.

## Setup

Factor `N = p·q`, `p ≤ q`, so `p ∈ [2, ⌊√N⌋]`. Let `D = √N` (domain size) and
`b = log₂ N`. A method is a sequence of **moves**; each move has a cost `c` and
either resolves a domain or reduces it by a factor `σ ≤ 1`.

## Move I — interval resolution (the only way to "test" a family at once)

Testing whether an interval `I` of length `W` contains a divisor of `N` is done by
`g = gcd(∏_{x∈I} x mod N, N)`. Computed naively this is `W` multiplications;
computed by **multipoint evaluation** of `f(X)=∏_{j=1}^{√W}(X−j)` at `√W` block
points (Pollard–Strassen; the point-shift is Bostan–Gaudry–Schost, a dense matmul),
it is

```
  C_resolve(W) = Õ(√W)   ring operations.                      (1)
```

Resolving the full divisor domain (`W = √N`):

```
  T_PS = C_resolve(√N) = Õ((√N)^{1/2}) = Õ(N^{1/4}).           (2)
```

## Move II — path-killing (directional / sawtooth binary search)

Split `D`, resolve the lower half (Move I on `W=D/2`), **kill** the empty half,
recurse. Total cost:

```
  T_dir = Σ_{i≥0} Õ(√(D/2^{i+1}))
        = Õ(√D) · Σ_{i≥0} 2^{-(i+1)/2}
        = Õ(√D) · 1/(√2−1)
        = Õ(√D) = Õ(N^{1/4}).                                  (3)
```

**Key fact:** the geometric series is dominated by its first term. Path-killing a
half per step does **not** beat a single interval resolution — the per-step
comparator costs `√(interval)`, and the first comparator already costs `N^{1/4}`.
To beat `N^{1/4}` you would need a comparator cheaper than `√(interval)` — see the
floor below.

## Move III — domain reduction by a residue sieve

A sieve mod `ℓ` reduces a domain by a density factor `σ_ℓ` **only where `N`
constrains the residue.** Decisive case analysis:

- **Divisor domain `p ∈ [2,√N]`.** For `ℓ ∤ N`, every residue `r = p mod ℓ` is
  admissible (take `q ≡ N·r^{-1} mod ℓ`), so `σ_ℓ = 1`. **The divisor domain is
  irreducible by residue sieves** — a sieve removes nothing. (If `ℓ | N`, `gcd`
  already gives the factor.) So on the divisor domain, Move III is void and you are
  left with `(2)`: `N^{1/4}`.
- **Midpoint domain `a` with `a²−N = □`.** Here `N` constrains `a mod ℓ`
  (`a² ≡ N`), so `σ_ℓ ≈ 1/2`. But the midpoint search's base length is the gap
  `|p−q| ~ √N` for balanced `N`, and traversing/sieving it costs `≥ √N ≫ N^{1/4}`.
  So sieving the midpoint domain is **more** expensive than Move I.

Conclusion: residue sieving cannot push the deterministic cost below `N^{1/4}`.
The improvement to `N^{1/5}` (Harvey–Hittmeir, this repo) comes from a *different*
domain — weighted-sum covering rows — not from sieve+interval combination, and
`N^{1/5}` is the best *deterministic* exponent known; beating it is open.

## Move IV — smooth-relation intersection (the productive reduction, and the record)

Replace "`a²−N` is a perfect square" by "`a²−N` (or a GNFS norm) is **smooth**."
Smooth values are **dense** (findable by sieving) and are **intersected** by F₂
linear algebra into a square congruence. Optimizing the smoothness bound:

```
  one domain  (Quadratic Sieve):  T_QS   = L_N[1/2, 1],
  two domains (GNFS, ℤ and ℤ[α]):  T_GNFS = L_N[1/3, (64/9)^{1/3}].   (4)
```

The `1/2 → 1/3` drop is *exactly* "intersect a second domain for a better
exponent." It is the deepest intersection known.

## Graph collapse — why it cannot be poly

Collapsing merges equivalent search states. The combined method is poly only if the
reachable state graph collapses to `poly(b)` distinct classes. But the number of
distinct interval-resolution blocks needed to cover `[2,√N]` is `Θ(N^{1/4})`
(from `(2)`), and the HH covering family has `Θ(N^{κ})` distinct `(a,b)` rows
([`../papers/sieve-barriers/BARRIER-FRONTIER.md`](../papers/sieve-barriers/BARRIER-FRONTIER.md)):
these are **distinct** (not mergeable), so collapse saves at most a constant.

## The combination theorem (why no backchannel beats the best member)

> **Claim.** For deterministic engines `E_i` with exponents `e_i`, the amalgamated
> supergraph with a backchannel has exponent `min_i e_i` — the best member.
>
> **Reason.** A published constraint `C` that reduces another engine's domain by a
> factor `2^k` is, by definition, `k` bits of information about the factor's
> location. Producing `C` in time `t_C`: recovering the half-sum `a* = (p+q)/2` is
> **deterministic-poly-time equivalent to factoring** (`p+q = N+1−φ(N)`; May 2004;
> [`../papers/sieve-barriers/ASTAR-DEEP-DIVE.md`](../papers/sieve-barriers/ASTAR-DEEP-DIVE.md)),
> and the leakage/slope analyses show every poly-time N-only quantity pins `o(b)`
> bits of the scale-free location. Hence a **cheap** (poly) constraint yields
> `k = O(1)` (a constant-factor speedup), and a constraint that yields `k = Ω(b)`
> costs as much as factoring. So the backchannel changes **constants, not the
> exponent**: `combined-exponent = min_i e_i`. ∎

## Result

```
  deterministic combined exponent  =  min( N^{1/4} (interval/path-kill),
                                           N^{1/5} (HH covering) )  =  N^{1/5}.
  general combined exponent        =  min( N^{1/5}, L_N[1/3] (GNFS) )  =  L_N[1/3].
```

**The theoretical combined complexity is `L_N[1/3, (64/9)^{1/3}]`** — the GNFS record
route. There is **no new, lower complexity** from domain reduction, collapse,
path-killing, or a backchannel, because (Move III) the divisor domain is
sieve-irreducible, (Move II) path-killing is comparator-bound at `√(interval)`,
(collapse) the states are distinct, and (the theorem) cheap shared constraints
carry no factor-location bits.

**The single thing that would change this** is a poly-time N-only computation that
pins `Ω(b)` bits of the factor's location — i.e. breaking `a* ⟺ factoring`. Under
the equivalence that puts factoring in `P`; it is exactly what the repo's leakage
nulls and the `N^{1/5}` barrier say does not exist by any route tried.

## Where a genuinely new exponent *could* come from (honest open direction)

Not from combining the engines above (that is `L[1/3]` by the theorem), but from a
**new intersection** — a third field, a tower/function-field sieve, or a different
smoothness structure. GNFS itself was such a breakthrough (`1/2 → 1/3`). Beating the
`1/3` *exponent* for general `N` is a 30-year open problem; known variants (MNFS,
tower NFS, SNFS) improve the **constant** or help **special** `N`, not the general
exponent. If you have a specific pair of domains whose intersection you believe
beats `L[1/3]`, that is the thing to write down and check — the formula above is the
template: give each domain's smoothness density and the intersection's cost, and
optimize. Everything else here already evaluates to `L[1/3]`.
