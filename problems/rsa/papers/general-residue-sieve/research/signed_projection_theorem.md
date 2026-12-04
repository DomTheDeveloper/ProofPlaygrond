# Four signed quadratic groups from one public product

Dom the Developer · December 2026

Let N=pq for distinct odd primes p<q and b=bitlength(N). For signs σ,τ∈{−1,+1} define

    Mσ=p−σ,  Kτ=q−τ,  gστ=gcd(Mσ,Kτ),
    Uστ=min(Mσ,Kτ)/gστ,  U*=min over the four sign pairs of Uστ.

There is a randomized N-only algorithm that always verifies its returned factor and, in expectation, uses soft-O(sqrt(U*)) modular work plus poly(b). More explicitly, the expected group-exponentiation setup uses O(b log(2+U*)) ring multiplications and poly(b) bit operations for random sampling, inversion, and Jacobi symbols. The searches use expected O(sqrt(U*) polylog(2+U*) polylog(2+b)) ring-sized arithmetic under fast polynomial multiplication. Standard big-integer arithmetic adds polynomial factors in b to the bit cost. The four quantities Uστ are retrospective instance parameters. The algorithm is never supplied those numbers, the labels, or the local signs.

## 1. Producing a public signed projection

Test whether N+1 is a perfect square t². If so the pair t−1,t+1 has product N, and under the promise these are the two primes. This deals with twin-prime inputs and can terminate the algorithm immediately. On remaining inputs all four pairs of ambient orders are unequal: equality would force q−p=τ−σ=2.

Choose D uniformly from the units modulo N, using rejection of nonunits. A proper gcd encountered while sampling may instead terminate with an exact factor. In the quadratic algebra R=(Z/NZ)[T]/(T²−D), conjugation changes the sign of T. By CRT the algebra is a product of its two local quadratic algebras. The two local Legendre symbols σ=(D/p), τ=(D/q) are independent fair signs because D is uniform in the units. The algorithm computes only the Jacobi symbol J=(D/N)=στ.

For a local prime r, write χ=(D/r). If χ=+1, the local algebra is Fᵣ×Fᵣ under conjugation swapping entries. Its norm-one group is cyclic of order r−1 and z/conj(z) ranges uniformly over it for uniform invertible z: the two entries are a uniform ordered pair of nonzero scalars and their ratio is uniform. If χ=−1 the algebra is Fᵣ² in the sense of the degree-two field extension, written F_{r²}; conjugation is Frobenius. Its multiplicative group is cyclic of order r²−1, and z/conj(z)=z^{1−r} maps it onto the norm-one subgroup, which has order r+1. Both maps are group homomorphisms with equally sized fibers. These computations give a direct finite-field proof of the sampling claim, a special case of Hilbert's Theorem 90.

For uniform invertible z over R use independent uniform coefficients x,y modulo N and accept when gcd(x²−Dy²,N)=1. Then z/conj(z)=z²/(x²−Dy²) needs one scalar inverse. In a split local algebra the accepted fraction is (1−1/r)², and in the field it is 1−1/r². The combined probability is at least (1−1/3)²(1−1/5)²=64/225. Thus rejection sampling costs an expected bounded number of tries, even in the smallest case. A proper norm gcd can yield an earlier factor. Rejections resample z for the SAME D; this preserves the public choice of sign lane. The norm-one element h obtained this way has independent uniform local components.

Let y=h^E, where E=N−J is public and positive. For M=p−σ and K=q−τ one has E≡σK mod M and E≡τM mod K. Therefore gcd(E,M)=gcd(E,K)=gcd(M,K)=g. The images of powering by E locally are cyclic groups of coprime orders A=M/g and B=K/g. Given D, components of y are independent and uniform in these images. Reject a global identity y=1 and draw z again for the same D. Because M≠K, AB≥2 and the acceptance probability is 1−1/(AB)≥1/2. In particular no sign choice can lead to endless identity rejection with positive probability. Exponentiation per draw uses O(b) quadratic-ring products. The expected number of accepted norm-units tried per D is at most two. The probability of sampling a unit D is itself at least (1−1/3)(1−1/5)=8/15.

## 2. Detecting unequal periods in a bounded window

On every accepted y, its local orders a|A and c|B are coprime and not both one. They are consequently different. If a<c, then y^a is the identity modulo p alone; if c<a, use c instead. This separating exponent is at most min(A,B) since min(a,c)≤min(A,B).

For integer width w≥1 use powers at exponents

    0,1,…,w−1, w,2w,…,w².

For each d from 1 to w² there exist k∈[1,w], i∈[0,w−1] with d=kw−i. The two corresponding powers agree at exactly one local field when d equals the smaller local period. At the other local field their two coefficients cannot both be equal. Thus at least one scalar coefficient list has a pair equal at exactly one of p,q. Run the fast complete scalar collision search separately on both coefficient lists, deduplicating only scalar values that agree globally. Its divisor-product/subproduct tree returns a proper gcd if there is a differing local equality; extra scalar collisions can only improve coverage. Both lists have ≤2w entries; construction by consecutive baby and giant steps uses O(w) ring products. The collision work is O(M(2w) log(2w)) scalar ring operations per list for polynomial multiplication cost M, plus sorting and gcd costs. All polynomial remainders can use monic divisors over the composite coefficient ring. Direct comparison of a quadratic residue or trace alone is not assumed sufficient.

## 3. Paying for the best lane without knowing it

At each w=1,2,4,… independently sample four fresh D's and, for each, draw a nonidentity projected element by the fixed-D protocol. For any w²≥U*, at least one sign lane guarantees success for every such accepted y. Its probability per fresh D is at least 1/4. Consequently the probability of passing an eligible width without success is at most λ=(3/4)^4=81/256, conditional on the prior history. This estimate remains valid if proper gcds terminate sampling early: one may conceptually reject those draws in the analysis, since early factor extraction only helps.

Let w₀ be the first dyadic width with w₀²≥U*. Costs up to w₀ sum geometrically in width, with O(log(2+U*)) projection setups. Beyond it the probability of reaching w=2ʲw₀ is at most λʲ. Since 2λ=162/256<1, summing λʲ·2ʲw₀ with any fixed polylog overhead gives soft-O(w₀). Expected setup time in the tail is bounded by a constant number of trials. Alternatively cap w at the first dyadic width with w²≥floor(sqrt N)+1 since every sign lane has Uστ≤p+1≤floor(sqrt N)+1. Repeat at the cap if needed; at that width every accepted projection succeeds. The uncapped tail bound above already suffices.

This is a parameterized guarantee. On the uniform worst-case bound supplied by these inequalities the sufficient width is O(N^{1/4}). A family with U* polynomially bounded in b admits expected polynomial bit complexity for this method. The estimates do not assert that arbitrary semiprimes have a small U*. Projection and finite-group counting are proved here in ordinary mathematics; the scalar combinatorics and earlier multiplicative projection have their separate kernel proofs.

The finite-field cyclicity, norm map and Hilbert-90 identity used here are covered in S. Kopparty, *Introduction to finite fields*, Theorem 14. https://www.math.toronto.edu/swastik/courses/finitefields-F23/intro.pdf
