# Generating a separating residue from the product

Dom the Developer · 3 December 2026

Given an integer $N\ge 2$, the deterministic generator returns a primality decision or an integer $z$ with $1<\gcd(z,N)<N$. It uses a weighted collision search derived from Harvey's fifth-root algorithm. Each successful branch returns the actual separating residue, its gcd with the input, and the complementary divisor. For two odd prime factors their half-sum and half-difference give the green and orange coordinates.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Markdown](paper.md) · [Original research package (ZIP)](residue_generator.zip)

## A smaller complete search

The Farey-first generator covers all balanced prime pairs with $O(N^{1/5})$ explicit baby and giant marks. It falls back to the earlier complete search when needed. A corresponding lower bound applies to covering a positive fraction of the **real** balanced hyperbola in the weighted-sum bin model. On four fresh 64-bit balanced products, the ratio of median runtimes was 8.21 in favor of the Farey search. On the earlier 72-bit product it generated 3,794 giant marks compared with 213,380.

[Addendum (PDF)](addendum.pdf) · [TeX](addendum.tex) · [Markdown](addendum.md) · [Download the updated generator](weighted_cover.zip) · [Farey cell implementation](research/farey_generator.py) · [Checked endpoint identities](lean/FareyCells.lean) · [Complete benchmark record](research/COVER_BENCHMARKS.md)

## Reproduce the results

From this directory, use Python 3.12 and run the following commands.

```sh
sha256sum -c SHA256SUMS
cd research
python -m pip install -r requirements.txt
python generate.py 319
python generate.py 2911 --farey
```

The generator returns $z=99$ with $\gcd(319,99)=11$ and complementary factor $29$. The complete implementation produced a verified divisor for every one of the 17,737 composites from 2 through 20,000 and correctly classified all 2,262 primes in that range. Its complete search takes $\widetilde O(N^{1/5})$ work with fast polynomial arithmetic, still exponential in the bit length of the input.

| Record | Contents |
|---|---|
| [Code and replay guide](research/README.md) | Complete and bounded generators, budgets, and sample commands |
| [Complete test results](research/complete_results.json) | All inputs through 20,000 and a separate 32–64-bit ladder |
| [Bounded test results](research/bounded_results.json) | Nine frozen 512–8,192-bit controls and independent collision checks |
| [Signed projection tests](research/smooth_results.json) | Constructed hits and ordinary controls with matched settings |
| [Lean proof guide](lean/README.md) | Proven statements, pinned dependencies, and independent kernel replay |

## Build the paper

The edition includes both the exact PDF and the source used to build it. With Pandoc and Tectonic available, run `pandoc paper.md --standalone -t latex -o paper.tex` followed by `tectonic -X compile paper.tex`.
