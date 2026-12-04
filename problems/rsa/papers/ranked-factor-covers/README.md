# Ranked interval covers for semiprime factor recovery

Dom the Developer · December 3, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean audit](../../lean/projects/antiprime-probability/RankedCoverAudit.lean) · [Verification transcript](verification.txt)

Supply a single integer. At rank 1 the algorithm searches a prefix starting at 1. Later ranks estimate the smaller prime using candidate ratios of the larger prime to the smaller. Each dyadic stage builds a common list of row offsets and tests the union of its clipped intervals using a polynomial over the integers modulo the input. The returned pair is sorted with the larger factor first.

For an inexpensive predictor of rank i at distance d from any positive multiple of the smaller prime up to the integer square root, the cost is quasi-linear in max(i, ceil(sqrt(i d))) up to factors polynomial in the input bit length. The algorithm needs neither i nor d in advance. The unconditional fallback has the classical Pollard–Strassen fourth-root exponent. The paper gives sharper bounds for specified input families and for the size of the covering lists.

## Replay

Run in this directory with Python 3, a C++17 compiler, and GMP development headers. The default command compiles the adjacent block-product engine in a temporary directory when needed.

```sh
python3 rank_search.py 14453
c++ -O3 -std=c++17 ../general-sieves/block_sieve.cpp -lgmpxx -lgmp -o /tmp/ranked-block-sieve
python3 rank_search.py 1735791284454236899 --engine /tmp/ranked-block-sieve
python3 rank_search.py 1735791284454236899 --uniform --engine /tmp/ranked-block-sieve
python3 rank_controls.py small --limit 32768 --engine /tmp/ranked-block-sieve
python3 rank_controls.py bench --engine /tmp/ranked-block-sieve
python3 rank_close.py --engine /tmp/ranked-block-sieve
python3 rank_barrier.py
python3 rank_menus.py verify --max-bits 20 --engine /tmp/ranked-block-sieve
python3 rank_menus.py decode 12912826036704670969 4 12505297 --engine /tmp/ranked-block-sieve
cd ../../lean/projects/antiprime-probability
bash verify.sh ranked
```

The mathematical solver uses integer arithmetic throughout. Available memory limits the row and column lists that a machine can actually construct. The Lean search is an executable specification using a reference width. Its certificates cover all positive widths. The native evaluator uses the square root of the merged interval length, removes duplicate columns, and evaluates products using a product tree and a remainder tree. The native implementation is tested against an independent literal enumeration of the padded cells.

## Results

- [Exhaustive controls](domain-results.json) cover all 8,110 semiprimes through 32,768. They check factor order, multiplication, interval clipping, first successful stage, squares, even inputs, and five prime controls.
- [Comparisons](benchmark-results.json) give every stage for the ranked and prefix schedules, including runs where the prefix costs less. Generated sample primes of up to 32 bits were certified by trial division.
- [High-bit controls](high-bit-results.json) record consecutive probable-prime pairs at four exact widths through 4,096 bits. GMP tested primality; factor multiplication and the first-midpoint Fermat check are exact. The timings separate fixture generation from factor recovery.

- [Fixed-list counts](barrier-results.json) enumerate every eligible prime in three balanced rows and measure early hits, including padding. For the row q = 1,048,583, only 47 of 12,295 choices are detected through budget 16.
- [Explicit menu controls](menu-results.json) check 2,565 certificates and 256 native decodes. A menu address can be reconstructed from known factors. Computing a successful address from the product in polynomial time is the open selection problem.

The paper proves that on a fraction tending to one in its specified balanced range the default list requires fourth-root work up to logarithmic factors. For the explicit family of ratio lists, at polynomial budget the address has k/2 + O(log k) bits on k-bit products. The lower bound counts distinct available lists and permits implicit construction.

The manuscript proves the analytic population estimates and asymptotic runtime bounds. Lean checks the finite coverage, ranked recovery, reconstruction, and rectangle cardinality inequalities. From this directory, rebuild the PDF with `tectonic paper.tex` or two runs of `pdflatex paper.tex`.
