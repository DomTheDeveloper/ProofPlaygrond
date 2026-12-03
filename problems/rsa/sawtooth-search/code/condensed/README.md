# Condensing the inverse sawtooth search

Dom the Developer

Given a balanced product $N=pq$, how many possible smaller factors can one exact calculation check, and how many calculations does it take to find the right interval? The experiments below measure those quantities separately. Each timing fixture uses two generated probable primes. Their product is public, and their values are retained for validation and for the explicitly supplied windows. The input contract for the public size bounds is two distinct odd primes of equal bit length $m$ whose product has $2m$ bits.

## One square test for an interval

Suppose $L \le q \le L+W \le \lfloor\sqrt N\rfloor$. For $W>0$, take the last continued-fraction convergent $a/b$ of $N/L^2$ with $b\le 2W$. Then $|a-bN/L^2|\le 1/(2W)$, including the case of an exact rational approximation. Write $q=L+x$. The quantity

$$
s = a(L+x)+\frac{bN}{L+x}
= aL+\frac{bN}{L}+\left(a-\frac{bN}{L^2}\right)x
  +\frac{bN x^2}{L^2(L+x)}
$$

is an integer at a divisor. The linear term varies by at most $1/2$, and the last term is increasing on this interval and bounded by $2NW^3/L^3$. Thus **$4NW^3<L^3$** guarantees an enclosure of width less than one. If the enclosure contains an integer $s$, test $s^2-4abN$ for a square and check both quadratic roots by exact division. An empty enclosure or a failed test excludes every divisor in the window. A singleton interval takes one division. This is the rational-approximation approach to short divisor intervals studied by Hiary. [Hiary, *A deterministic algorithm for integer factorization*](https://arxiv.org/abs/1408.2608)

## Wider certified intervals with LLL

For a half-open interval $[A,A+X)$, put $f(x)=A+x$. Choose an integer $r\ge1$, set $d=2r+1$, and build rows from the coefficients of

$$
N^{r-j} f(x)^j\quad (0\le j\le r),\qquad x^j f(x)^r\quad (1\le j\le r).
$$

Scale column $k$ by $X^k$. The triangular basis has determinant
$D=N^{r(r+1)/2}X^{d(d-1)/2}$.
At any offset $x_0\in[0,X)$ with $A+x_0=q\mid N$, every basis polynomial is divisible by $q^r$ at $x_0$. The same holds for every integer combination. LLL with parameter $3/4$ returns a first vector of norm at most $2^{(d-1)/4}D^{1/d}$. For its unscaled polynomial $h$, Cauchy–Schwarz bounds $|h(x_0)|\le\sqrt d\,\|v\|_2$. Hence

$$
\sqrt d\,2^{(d-1)/4}D^{1/d}<A^r
\quad\Longrightarrow\quad h(x_0)=0.
$$

The code checks the sufficient condition using integers, checks the actual norm, extracts integer roots, and verifies each divisor by division. No integer root in the interval proves that interval empty. For comparable factors and fixed dimension, the sufficient width grows up to a constant times $N^{r/(2d)}$. The exponents are $1/5$ at dimension 5 and $2/9$ at dimension 9. As dimension increases they approach the familiar $1/4$ partial-information exponent. [Coppersmith, *Finding a Small Root of a Bivariate Integer Equation; Factoring with High Bits Known*](https://doi.org/10.1007/3-540-68339-9_16)

## Measurements

| Product bits | Tangent unknown bits | Median ms | 5D unknown bits | Median ms | 9D unknown bits | Single run (s) |
|---:|---:|---:|---:|---:|---:|---:|
| 512 | 84 | 0.022 | 98 | 6.9 | 109 | 0.170 |
| 1,024 | 169 | 0.045 | 200 | 18.2 | 223 | 0.797 |
| 2,048 | 340 | 0.122 | 405 | 76.9 | 451 | 4.49 |
| 4,096 | 681 | 0.529 | 815 | 450.0 | 906 | 24.07 |

The high bits for these runs came from the generated smaller factor. Each width column is the base-2 logarithm of the number of candidate integers at entry. For each size the tangent solver recovered 9/9 positive windows at each of two widths (16 unknown bits and the tabled width), and excluded the neighboring negative windows. The 5-dimensional solver recovered 3/3 products per size. The 9-dimensional solver recovered one per size. A separate exhaustive comparison checked 69,895 small intervals with direct divisibility. Supplied-window times include root extraction and exact division. The lattice times also include the GMP subprocess. Generation and compilation are excluded.

## What the modulus alone gives

Let $B=2^m$. Since $p\le B-1$, the public interval for $q$ starts at the first odd integer at least $\max(B/2,\lceil N/(B-1)\rceil)$ and ends at the last odd integer at most $\lfloor\sqrt N\rfloor$. Write the endpoints as $L,U$. For each method we choose a uniform certified tile length using $N,L$ only. For the lattice cover the tile length is the largest certified power of two. The resulting count measures the size of that explicit cover. Adaptive searches may use a different cover.

The integer half-sum $S=(p+q)/2$ belongs to $[\lceil\sqrt N\rceil,\lfloor(N+L^2)/(2L)\rfloor]$. Its real span above $\sqrt N$ is bounded by $(\sqrt N-L)^2/(2L)$. To count surviving half-sums without materializing them, impose the parity of $S$ from $N\bmod4$, then require $S^2-N$ to be a square modulo each consecutive odd prime $\ell$ while the combined period fits inside that interval. For $\ell\nmid N$, there are $(\ell+\chi_\ell(N))/2$ allowed residues. Indeed, $(S-y)(S+y)=N\bmod\ell$ has $\ell-1$ ordered solutions. Exactly $1+\chi_\ell(N)$ of these have $y=0$, and all other square roots occur in pairs. Here $\chi_\ell$ is the Legendre symbol. The Chinese remainder theorem multiplies the local counts. Counting whole periods gives a rigorous lower bound on the number of survivors for this particular wheel. The residual interval can add survivors. A prime dividing $N$ is handled directly.

| Product bits | Common leading bits of public q interval | log₂ tangent tiles | log₂ dimension-9 tiles | log₂ lower bound on half-sums passing the wheel |
|---:|---:|---:|---:|---:|
| 512 | 2 | 168.33 | 140.76 | 206.57 |
| 1,024 | 2 | 339.04 | 282.78 | 430.88 |
| 2,048 | 2 | 680.27 | 567.70 | 886.81 |
| 4,096 | 2 | 1,362.67 | 1,135.48 | 1,807.59 |

Entries are sample medians, rounded after computing exact integer counts. The nine fixtures at each size have the two leading bits of each prime set at generation. The solver uses only the equal-length promise and $N$. This sampling choice limits how broadly the medians apply. The public scan tested the first 256 tangent tiles of each large input and recovered 0/36 factors. On a separate small-input set with only the leading bit fixed and rejection for product length, a complete public scan recovered all 35 products, five per size from 16 through 64 bits in increments of eight. At 64 bits it visited a median of 382,918 tiles. Large-input counts in the table were computed from endpoints without traversing the cover. The wheel column counts half-sums. Its entries and the tile counts use different coordinates.

A second cohort used independent random starts with only the top prime bit set and rejected products of the wrong length. Across nine products per size the median public prefix was again two bits. The median log₂ dimension-9 cover sizes were 141.50, 282.68, 568.51 and 1,137.23. The 256-tile scan recovered 0/36 on this cohort.

## A limit of modular box filters

Let $[a,b]$ be any smaller-factor interval with $b^2 \le N$, and let the cofactor range from $\lceil N/b\rceil$ to $\lfloor N/a\rfloor$. Suppose a filter only requires one value in each range with $xy\equiv N\pmod M$. **If $b-a\ge M$, every such box passes.** Indeed the real cofactor interval has length $N(b-a)/(ab)\ge b-a\ge M$. Both ranges therefore contain representatives of all residue classes modulo $M$. Choose $x\equiv1$ and $y\equiv N$. When $M$ is coprime to $N$, both residues are units. The routine `modular_box_witness` gives the actual representatives.

The conclusion holds for a collection of congruences with combined period $M$. For this test to eliminate even one full tile spanning $2^{906}-1$ at the measured 4,096-bit width, that period must reach at least $2^{906}$. Reaching that period is only a necessary condition. The proof assumes independent coordinate ranges and a product congruence. Primality of the actual representatives or an exact relation coupling their positions adds information beyond the filter.

## Reproduce

Python 3 with SymPy, C and C++ compilers, and the GMP development libraries are required. Run these commands from this directory.

```sh
cc -O2 fixtures.c -lgmp -o fixtures
c++ -O2 -std=c++17 reduce_basis.cpp -lgmpxx -lgmp -o reduce_basis
./fixtures > pairs.txt
python benchmark_windows.py < pairs.txt
python benchmark_geometry.py < pairs.txt
./fixtures --ordinary | python benchmark_geometry.py
```

## Paths forward

A public interval locator could be tested by having it return a bounded list of certified intervals from $N$, then checking each interval with the solvers here. Record list length, location cost, and end-to-end verified recovery separately. Recovering the numerical sawtooth index after factoring additionally requires the two exact prime ranks.
