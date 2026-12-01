# RSA-280: what we can observe, and why we cannot factor it

RSA-280 is an **open** RSA Factoring Challenge number — **928 bits, 280 decimal
digits**, no published factors. We have only `N`. This note gathers (1) what 1000
same-size mirrors with *known* factors reveal about it, and (2) a sourced research
synthesis of every trick that might narrow the search — and why none of them
dents a general 928-bit modulus.

```
N mod 4 = 1,  N mod 8 = 5,  N mod 3 = 1
N = 1790707753365795418841729699379193276395981524363782327873718589639655966058
    578374254964039644910359346857311359948708984278578450069871685344678652553
    655035251602806563637363071753327728754995053415389279785107516999221971781
    597724733184279534477239566789173532366357270583106789
```

## 1. The 1000 mirrors (`rsa280_mirrors.py` → `codes/rsa280_mirrors.json`)

Each mirror is a **faithful** same-size key: two independent uniform 464-bit primes
(exactly how an RSA key is made), rejection-matched to 928 bits and `N ≡ 1 (mod 4)`.
Because we chose the primes we know them, so we can measure everything an attacker
wishes they could read off `N`.

**First finding — "as close as possible" is a trap.** A balanced semiprime cannot
be both *close to N in value* and *realistically gapped*. Value-closeness forces
`q ≈ N/p ≈ √N ≈ p`, i.e. `|p−q|` tiny — the Fermat-weak case. Our faithful mirrors
therefore sit far from `N` in value (`|N′−N|` is a ~925-bit number, median) while
matching its structure. The impossibility is itself the point: **RSA-280 lies near
no small-gap semiprime we could exploit.**

**Observable from `N` alone (confirmed generic across 1000 mirrors):**

| quantity | distribution over mirrors | meaning for RSA-280 |
| --- | --- | --- |
| `(p mod 4, q mod 4)` | (1,1): 506 · (3,3): 494 | `N≡1 mod 4` ⇒ `p,q` both ≡1 **or** both ≡3; `N` alone cannot say which |
| `(p+q) mod 8` | 2: 505 · 6: 495 | pinned to `p+q ≡ 2 (mod 4)`; the mod-8 bit is a coin flip |
| `N` a sum of two squares | True 506 · False 494 | equals the "both ≡1 mod 4" case — **undecidable from `N`** (≈50/50) |

So the public residue deductions in `challenge_notes.json` are exactly the generic
constraints — they carry no extra information that narrows the factors.

**Measurable only with the factors (confirms every shortcut is hopeless):**

| quantity | over 1000 mirrors | consequence |
| --- | --- | --- |
| factor gap `|p−q|` | median **2^462** (min 2^449) | balanced; no closeness to exploit |
| Fermat distance `(p+q)/2 − ⌈√N⌉` | median **2^456** steps | Fermat/Lehman/Hart need ~2^456 steps — dead |
| `p−1`, `p+1`, `q−1`, `q+1` rough part (after stripping primes < 10^6) | median **~445 of 463 bits** survive | `p±1` are *not* smooth |
| mirrors with any `p±1` or `q±1` < 10^6-smooth | **0 / 1000** | Pollard `p−1` / Williams `p+1` will never fire |

These are the empirical bounds: for a generic same-size key, `|p−q| ~ 2^462`,
Fermat is ~2^456 steps away, and the probability that `p±1` is smooth enough for a
`p±1` method is effectively zero (0/1000). RSA-280 is overwhelmingly one of these
generic keys. Our own toolkit tops out at a **159-bit** balanced split
(`SELF-CHALLENGES.md`); RSA-280 is 928 bits. We cannot factor it, and the mirrors
show exactly why every structural method we built is inapplicable.

## 2. Can anything limit the search domain? (research synthesis)

Two background research passes (arxiv / eprint / primary sources) looked for any
technique that narrows where `p`, the sum `p+q`, or the difference `p−q` can lie.
Reference points for a 928-bit `N`: GNFS costs ≈ **L_N[1/3,1.923] ≈ 2^83**
operations (the real thing to beat); the best *deterministic* bound is
**N^(1/5) ≈ 2^186** (Harvey 2021). "Narrowing" matters only if it beats these.

| technique | what it needs | how much it narrows | helps RSA-280? |
| --- | --- | --- | --- |
| Fermat / Lehman / Hart | nothing | deterministic N^(1/3)=2^309; poly only if `|p−q| ≲ N^(1/4)` | **No** (gap is ~2^462) |
| Coppersmith "factoring with a hint" | **~½ the bits of `p`** (≈232) | polynomial *with* the leak; nothing with 0 bits | **No** (no leak) |
| Residue / QR / Jacobi sieve on `p+q` | only `N` | `s²−4N` a QR mod each small ℓ prunes ~2^55 — **sub-polynomial**, exponent 1/2 untouched | **No** |
| Implicit factoring (May–Ritzenhofen) | ≥ 2 moduli sharing bits | n/a to one modulus | **No** |
| Batch GCD (Heninger; Bernstein) | a corpus with a repeated prime | `gcd(N,N′)=1` for a good key | **No** |
| deterministic Pollard–Strassen → Harvey | nothing | genuine exponent drop 1/4→2/9→**1/5**, but 2^186 ≫ NFS | lowers exponent, not below NFS |

**Conclusion of the search-domain question:** for a single, no-leak, balanced
928-bit modulus, *nothing* reaches below sub-exponential NFS. The residue/Jacobi
sieve — the one thing computable from `N` that genuinely thins the factor-sum
axis — removes only ~2^55 of a 2^462 interval (it is the sieving already inside
QS/NFS), leaving the exponent at ½. Coppersmith's sharp **50%-of-the-bits** cliff
and Harvey's no-leak **N^(1/5)** are the surprising results, but the first needs a
leak and the second is 2^186. (Our own `sawtooth_frontier.py` reaches the same
verdict independently: certifying the factor-sum axis costs Θ(√N).)

## 3. The only real route: GNFS — and its cost

The sole method that factors a general 928-bit modulus is the **General Number
Field Sieve**, unchanged in complexity since the 1990s. Concrete records (primary,
high-confidence): **RSA-240** (795-bit, 2019) ≈ 1000 core-years; **RSA-250**
(829-bit, 2020) ≈ **2700 core-years**, 405M×405M matrix (Boudot–Gaudry–Guillevic–
Heninger–Thomé–Zimmermann, eprint 2020/697). **Sieving dominates (~80%)** and is
embarrassingly parallel; linear algebra (block Wiedemann) is the memory bottleneck.
Polynomial selection (Kleinjung, Murphy-E; degree 6) is a cheap first stage that
optimizes sieving — it does **not** shortcut a general modulus, and RSA-280 has no
special form, so the faster SNFS does not apply.

> **Reported but unverified (post-dates this assistant's training cutoff; relayed
> from web research, treat as unconfirmed).** The research pass reports that in
> autumn 2026 the public record moved to GPU-GNFS runs orchestrated with AI agents
> — RSA-260 (862-bit, well documented: Cognition blog), RSA-896 (896-bit, *thinly*
> documented, single announcement), and an unconfirmed RSA-270 (Wikipedia-only).
> If accurate, these are a **hardware/engineering constant factor, not new math**
> (GNFS complexity unchanged), and would put RSA-280 at an *extrapolated* ~70–80
> GPU-years / ~2 weeks on a few-thousand-GPU fleet / order $1–2M. I cannot verify
> these claims from here; the RSA-280 estimate is an L-function extrapolation, not
> an achieved result. The 2019–2020 figures above are the solid baseline.

Debunked / inapplicable: Schnorr 2021 "SVP factoring" (eprint 2021/933, does not
scale); sublinear-qubit factoring (Yan 2022, arXiv 2212.12372 — real runs reach
only ~70–80-bit integers); batch NFS and tower-NFS (do not apply to one RSA
modulus). **Shor** is far out of reach: ~1M physical fault-tolerant qubits for
2048-bit (Gidney 2025, arXiv 2505.15917); 928-bit needs somewhat fewer but still
hundreds of thousands with error correction that does not yet exist.

## Bottom line

We cannot factor RSA-280, and the mirrors show precisely why: it is a generic
balanced 928-bit key — `|p−q| ~ 2^462`, Fermat ~2^456 steps off, `p±1` not smooth
(0/1000), no leaked bits, no special form. **No known technique limits the search
domain of such a modulus below sub-exponential NFS** (the computable residue sieve
saves only ~2^55). The only route is a full GNFS computation — thousands of
core-years classically, or, *if* the relayed 2026 GPU-GNFS records hold, tens of
GPU-years of brute engineering with no new mathematics. Our contribution here is
the honest map: what is observable (nothing that helps), what the structural
attacks need (structure RSA-280 does not have), and where the real cost lives
(sieving, at the NFS exponent).

### Sources (from the research passes; verify independently)

GNFS records: eprint 2020/697 / arXiv 2006.06197; RSA-250 announcement
caramba.loria.fr/rsa250.txt. Fermat threshold: Erra–Grenier eprint 2009/318.
Coppersmith hint: Eurocrypt'96 / J. Cryptology 1997; Howgrave-Graham CaLC 2001.
Implicit factoring: May–Ritzenhofen PKC 2009. Batch GCD: Heninger et al. USENIX
2012 (factorable.net). Deterministic bound: Harvey arXiv 2010.05450 (N^(1/5));
Hittmeir arXiv 1608.08766, 2205.10074. Shor: Gidney–Ekerå arXiv 1905.09749,
Gidney arXiv 2505.15917. Debunked: Schnorr eprint 2021/933; Yan et al. arXiv
2212.12372 (rebuttal arXiv 2307.09651). 2026 GPU records (UNVERIFIED, post-cutoff):
relayed from web reports; not independently confirmed here.
