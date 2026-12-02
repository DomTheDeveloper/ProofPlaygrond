# Knowing N: Exact Reversible Dynamics and the Missing Factor Selector

**Dom the Developer · December 2, 2026**

[Reading page](https://domthedeveloper.com/math/problems/rsa/main/known-n-reversibility/) · [PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean proof core](lean/) · [Verification](verification/) · [Main papers](../)

Knowing the product permits an exactly reversible transition rule that depends on that product. This paper proves a complete orbit description for one such rule, supplies a public seed whose orbit contains a factor, and gives efficient jumps and inverse coordinates. The general problem still open is selecting a useful coordinate efficiently from the product alone.

The publication also advances that problem in three directions: conditional recovery from short factor periods, completion from mixed high-bit and low-bit boxes, and a lower bound on explicit candidate lists restricted to a low-product signature. The paper includes complete written proofs and states the narrower scope of its Lean companion.

## Exact reversible dynamics

For odd N and odd states modulo M = 2^k,

$$
T_N(x)=2+Nx^{-1}\pmod M,
\qquad T_N^{-1}(y)=N(y-2)^{-1}\pmod M.
$$

Put

$$
h_N(x)=N+1-(x-1)^2,\qquad
s=\min(k,v_2(h_N(x_0))).
$$

The orbit is exactly the congruence class of x₀ modulo 2^s, with length 2^(k-s). Both directions are exact. Specified jumps use binary matrix powering, and the coordinate of a supplied target state can be recovered one bit at a time.

For odd distinct-prime N = pq, choose seed 3 when N is 7 modulo 8, and seed 1 otherwise. If both factors fit below M, the seed's orbit contains a factor. The paper also proves that M > 3√N suffices for a proper gcd witness. These coverage results do not bound the first useful index by a polynomial in the input bit length.

The map belongs to the classical inversive-congruential family. The paper cites the primary literature and makes no novelty-priority claim.

## Further proved results

### The coordinate is an exact low-bit correspondence

If F(t) is the state at index t in an orbit with parameter s, then

$$
v_2(F(t)-F(u))=s+v_2(t-u).
$$

After normalization, the coordinate is a bijective 2-adic isometry. Each output bit equals the corresponding index bit XOR a function of lower index bits. Fast navigation therefore preserves the low-bit branching structure; it does not automatically discard factor candidates.

### Short factor periods give a short gap list

With d = p-q, the factor periods are

$$
P_p=\frac{2^k}{\gcd(2^k,d-2)},\qquad
P_q=\frac{2^k}{\gcd(2^k,d+2)}.
$$

If one factor has period at most L = 2^r, then d is congruent to 2 or -2 modulo 2^k/L. At most 2L positive gaps below 2^k need exact discriminant checks. This is a positive polynomial-time result on the promised family where L is polynomially bounded. It does not show that arbitrary semiprimes have short factor periods.

For the fixed example N = 6179, k = 8, L = 2, the gap list is {2,126,130,254}. Only 130 makes d²+4N a square, giving 167 and 37.

### High prefixes and low residues can complete each other

An interval L ≤ q ≤ U forces

$$
\lceil N/U\rceil\le p\le\lfloor N/L\rfloor.
$$

If a complete family of residue boxes has aᵢ compatible first coordinates and bᵢ compatible second coordinates in box i, exact completion requires at most

$$
Q=\sum_i\min(a_i,b_i)
$$

candidate quotient checks. The construction cost of the family must also be counted. A product interval of width strictly less than the residue modulus gives an exact stopping certificate: two products in that interval with the same residue must coincide.

The fixed seven-bit example N = 8051 starts with 13 odd smaller-factor candidates. Partner envelopes and residues remove four; nine exact checks leave the pair (97,83). This demonstrates correctness on a small complete domain, without a speedup claim.

### A precise low-information limitation

Let ℓ count primes in [2^(k-1),2^k). Group their distinct pairs by (N modulo 2^k, bit length of N). Pairs within one group have disjoint prime endpoints. A proper gcd witness below 2^k must be one of those endpoints, so a single state cannot witness two products in the same group.

Some group therefore needs at least ceil(binomial(ℓ,2)/2^k) candidates from any guaranteed list chosen using only that signature. Rosser-Schoenfeld's explicit prime-count bound makes this Ω(2^k/k²). With an additional a-bit summary and at most K candidates per summary, the same model requires

$$
a+\log_2 K\ge k-2\log_2 k-O(1).
$$

This is a lower bound for the stated information-restricted list model. A selector using the full N is outside its hypothesis. It is not a general factoring lower bound.

## Proof and evidence scope

| Component | Evidence | Remaining qualification |
| --- | --- | --- |
| Exact modular orbit class and period | Complete written proof; fixed exhaustive controls | Full modular-domain/cardinality proof not yet in Lean |
| Matrix coefficient divisibility | General induction and matrix-power identification in Lean | Remaining modular reachability links are written |
| Inverse identities and XOR erasure | General Lean theorems and exact controls | Unit hypotheses are explicit; the other operand remains in the state |
| Public seed | Written orbit coverage; Lean operand-residue coverage | No general bound on first useful index |
| Isometry, factor-gap periods, and conditional short-gap recovery | Complete written proofs; Lean gap identities; bounded controls | No claim that the short-period promise always holds |
| Residue boxes and product window | Written proofs and controls; Lean product-window certificate | Efficient construction of a small complete family is open |
| Restricted-signature bound | Complete matching/counting proof, cited prime-count input, finite controls | Does not restrict arbitrary computations on full N |
| Reverse-boundary lists | Lean completeness, list-length and validation results; written cost accounting | A short enumerable list is an assumption, not an output of the theorem |

The [Lean README](lean/README.md), [audit](lean/Audit.lean), and [receipt](lean/verification.json) identify all **26 formally checked theorems**. The terminal axiom dependencies are limited to the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `native_decide`, custom axiom, or unsafe proof shortcut is permitted by the verifier.

## Reproduce the bounded checks

From this directory, with standard-library Python 3:

```sh
python3 verification/toy_reversible_experiments.py
python3 verification/selector_controls.py
```

The programs accept no target input. They use the fixed small synthetic domains recorded in [the original controls](verification/toy_reversible_results.json) and [the selector controls](verification/selector-results.json). Generated factors are used for validation, separately from the N-only transition and propagation rules. Finite controls support the written proofs and do not establish asymptotic speed by extrapolation.

For the pinned local Lean build:

```sh
python3 lean/verify.py --lean /path/to/lean-4.35.0/bin/lean --mathlib /path/to/mathlib4
```

The verifier compiles only this proof project and its audit. It performs no network or GitHub Actions calls.

## Build the paper

The TeX source includes its bibliography and requires no external figures. With a complete TeX Live installation:

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The publication PDF was rendered through Pandoc's native Word math and LibreOffice because the available TeX launcher lacked its format bundle. The portable fallback [build_pdf.py](build_pdf.py) reproduces that route using installed Pandoc, python-docx, and LibreOffice; its output layout can differ from pdfLaTeX. [Publication verification](verification/publication.json) records the actual rendering route, page review, and artifact hashes.

## Paths forward

1. Connect the formally checked matrix coefficient core to the complete finite modular orbit theorem.
2. Construct complete families of mixed high-prefix and low-residue boxes while bounding both construction time and Q.
3. Seek a full-N statistic that locates a useful orbit index, with its evaluation cost included.
4. Extend the promised short-period family only with a proved structural condition or a proved bound on a complete gap list.

The publication proves exact reversible operations and several conditional recovery mechanisms. Efficient general factor selection remains open.
