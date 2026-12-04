# A general sieve for equalities and the cost of a guaranteed search

Dom the Developer · December 2026

## Equality partitions

Let N=pq with distinct primes, and let a public procedure generate any list of integer labels indexed by I. Reduce the labels modulo N. Each hidden prime r induces an equivalence relation on I by equality of its reduced labels in F_r. A pair of indices separates the two prime factors exactly when these equivalence relations differ. Indeed the gcd with N of the difference of the two labels is then the prime at which the equality holds. Conversely a proper gcd identifies just such an equality. A zero test is incorporated by adjoining the label 0. Inputs may be correlated or computed adaptively. The theorem applies to each realized list and gives no resource guarantee for constructing that list.

## Subquadratic comparison without saturation failures

Keep one copy of each global label, along with its original index. There are s distinct residues x_i. Construct F(T)=∏ᵢ(T−xᵢ) in (Z/N)[T] and simultaneously evaluate its derivative at the s labels. The identity Dᵢ=F′(xᵢ)=∏_{j≠i}(xᵢ−xⱼ) follows by the product rule over any commutative ring. A product of residues is a unit precisely when every factor is a unit. Thus gcd(N,∏ᵢDᵢ)=1 proves all pair differences are units. Otherwise a product tree on Dᵢ, descended towards a child with nonunit product, produces i with Dᵢ nonunit. Apply the same rule to the differences from i, substituting 1 for its self difference. The selected leaf is nonzero modulo N because the labels were deduplicated. Its gcd therefore lies strictly between 1 and N. This last argument works for every composite modulus, including prime powers.

At each descent only one child gcd is needed, since a nonunit parent with one unit child forces the other child to be nonunit. The algorithm uses at most 2+2 ceil(log₂ s) gcds on nontrivial lists. Even when every Dᵢ vanishes modulo N it returns a genuine pair. For N=15 and labels (0,10,6,1) every Dᵢ vanishes. The recovered difference between labels 0 and 10 has gcd 5.

For polynomial multiplication cost M_R(s) over R=Z/N, the monic subproduct tree and remainder tree require O(M_R(s) log s) ring operations under the standard fast multiplication/division cost model. No inversions of differences are required because the divisions are monic. Computing the derivative and the two scalar product trees adds O(s) operations. Sorting and deduplication of the original t labels cost O(t log t) comparisons. The stored polynomial trees take O(s log s) residues. Bit costs also depend on the size of N. The implementation uses FLINT for polynomial arithmetic and explicitly traverses the monic remainder tree. Multipoint evaluation and the ring arithmetic are standard algorithms [1].

## Arbitrarily many coordinates

Apply the same definition of equality to entire vectors in (Z/N)^d. A full-vector partition discrepancy forces a scalar partition discrepancy in at least one coordinate, since at the other prime a coordinate of the unequal vector pair differs. Check the d scalar projections until a factor is obtained. Once p and q are known, sort the full distinct vectors by their reductions at each prime and check for equal adjacent keys. This returns an actual full-vector separating pair if it exists. An unrelated scalar collision may instead reveal a factor on an input where both vector partitions are identical. The code reports that case separately. If all scalar projections miss, both vector partitions are identical. Deterministic comparison complexity is O(d M_R(s) log s) ring operations plus sorting and O(ds log s) coordinate comparisons on a distinct input list. Flattening a nested coordinate system has the same guarantee for any finite number of coordinates.

The vector study checks every three-element sublist of a public 36-vector collection at each of five distinct semiprimes. Of 35,700 comparisons, 16,495 exhibit an actual full-vector discrepancy. Another 12,739 produce an incidental scalar factor even though the full-vector partitions agree.

## Exact success laws for uniform random labels

For s distinct labels chosen uniformly without replacement, miss probability is

    (p)_s (q)_s / (pq)_s,

with falling factorial (r)_s taken to be zero for s>r. Once global repeats are absent, a miss requires injectivity at both primes. Count the ordered CRT injections and divide by the number of ordered lists. In particular a hit is certain for s>min(p,q) as long as s≤N. A union bound gives hit probability at most binom(s,2)(p+q−2)/(N−1). If p≤q, the conditional probability of extending an i-label miss is (p−i)(q−i)/(N−i)≤1−i/p. This gives hit probability at least 1−exp(−s(s−1)/(2p)) for s≤p+1, and 1 above that. For balanced p,q the constant-probability threshold is therefore Θ(√p)=Θ(N^{1/4}). Faster comparison of the same labels does not alter this sampling threshold.

If a procedure instead generates t independent uniform labels with replacement, both local equality partitions must agree exactly for a miss. For any common partition with j blocks there are (p)_j(q)_j ways to label the blocks, giving

    Pr(miss)=N^{−t} sum_{j=0}^{min(t,p,q)} {t brace j} (p)_j(q)_j.

The braces are Stirling numbers of the second kind. The exhaustive tests directly verify both formulas for samples of up to four labels on three semiprimes.

## Two explicit generators

For a fixed unit a mod N and w≥1 use the 2w exponent marks

    0,1,…,w−1,w,2w,…,w².

Every 1≤u≤w² can be written as jw−i with 0≤i<w, 1≤j≤w. Feed the corresponding modular powers to the collision sieve. A split occurs exactly when ord_p(a) and ord_q(a) differ and the smaller order is at most w². Equal orders produce identical equality partitions on every possible exponent set. If unequal with smaller order h≤w², take the mark difference h, so that exactly one local equality holds. Conversely every separating pair gives a nonzero mark difference of at most w² divisible by a local order. Global duplicates can be removed safely. Public powering a↦a^L replaces each local order h by h/gcd(h,L).

For integers the same difference cover gives an unconditional factor search, independently of any order assumption. Construct B(T)=∏_{i=0}^{w−1}(T−i) and evaluate at jw for j=1,…,w. The block products cover every integer from 1 through w² exactly once. For w²<N a proper divisor is returned exactly when the least prime divisor of a composite N lies at most w². Indeed the product over blocks equals (w²)! mod N. If its gcd is nonunit, the two binary product-tree descents above select j,i with proper gcd(N,jw−i). The entire inspected range lies below N, guaranteeing the selected number is nonzero modulo N. Taking w=ceil(sqrt(floor(sqrt(N)))) covers the least divisor of every composite. The trivial N≤4 cases are immediate. With fast polynomial and modular arithmetic the bit-operation cost is soft-O(N^{1/4}). This is the classical Pollard–Strassen principle [2,3]. It supplies a general deterministic construction here. The exponent is exponential in the bit length.

## Unconditional block measurements

One independently seeded balanced semiprime at each bit length, with both factors checked prime. The solver received only N and always used its proved complete width.

| N bits | Block width | Integers covered | Online seconds |
|---:|---:|---:|---:|
|32|231|53,361|0.00251|
|40|899|808,201|0.0116|
|48|3,682|13,557,124|0.0437|
|56|15,096|227,889,216|0.270|
|64|56,859|3,232,945,881|2.487|
|72|237,248|56,286,613,504|12.244|

For N=3168138414521164122221, the recovered pair is 55991841533 and 56582143537. The final witness 55991841533 is the difference of giant 55991951488 and baby 109955. This run used 36 gcd calls. Separate exhaustive comparisons check 10,280 scalar lists and 11,994 integer-block decisions. The 72-bit result is a verified run of the deterministic implementation. Its universal completeness follows independently from the block proof.

Install python-flint 0.9.0 and run collision_checks.py for the original 32–64-bit panel. Supply --widths 72 --output replay72.json for the additional 72-bit run, or run block_sieve.py on a single input. Run vector_checks.py for the vector census. Running collision_sieve.py with --values checks arbitrary labels, and --bases applies the finite-order window. Source and generated input construction are included. Timing is measured on this host.

[1] FLINT, [Multipoint evaluation and interpolation](https://flintlib.org/doc/algorithms/polynomials/subproduct-tree.html).

[2] E. Costa and D. Harvey, [Faster deterministic integer factorization](https://doi.org/10.1090/S0025-5718-2013-02707-X).

[3] M. Hittmeir, [A babystep-giantstep method for faster deterministic integer factorization](https://doi.org/10.1090/mcom/3313).
