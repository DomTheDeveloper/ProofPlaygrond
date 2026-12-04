# A large common odd factor that the public projection removes

Let r=2^e−1 be a Mersenne prime and s=e+16. In a common dyadic band choose two odd positive multipliers k<l with r·max(k,l)<2^s such that p=rk·2^s+1 and q=rl·2^s+1 are prime. Then p<q<2p. The generator scans the prescribed bands in ascending order, starting at [2048,4096), and takes the first two primes of the first qualifying band. Candidate screening uses FLINT. Each accepted prime carries an integer witness a with a^((p−1)/2)=−1 modulo p, certifying primality by Proth's theorem. Lucas–Lehmer verifies r separately.

The solver sees only N=pq, a public width limit 256 and its seed. For m=p−1 and n=q−1 the congruence N−1 ≡ n (mod m) gives gcd(m,N−1)=gcd(m,n)=r·2^s·gcd(k,l); the reverse congruence also holds. Therefore raising a uniform unit to N−1 gives local image group sizes k/gcd(k,l) and l/gcd(k,l). These sizes are coprime. Once the projected base is different from 1 globally, its local orders must differ and the smaller order is at most min(k,l)/gcd(k,l). A window with w² at least this bound always finds a split. The record validates the actual nonzero modular difference and both factors.

For comparison, let a be a uniform unit modulo N and consider any number of probes with this same base which test a^E=1 at either prime, where all admissible positive E have prime factors in a dictionary excluding r. Exponents and the sequence of probes may be chosen adaptively under this restriction. Since r divides p−1 and q−1 exactly once here, each local order is r-free with probability 1/r (cyclicity of a finite-field unit group). Existence of any local hit requires at least one of the local orders to be r-free. Its probability is 2/r−1/r² by CRT independence. This upper bound still holds if the search tests a^E=−1 as well, since r is odd and the required order divides 2E. For T independently chosen unit bases a union bound gives T(2/r−1/r²). This comparison concerns individual identity or sign probes; arbitrary differences among their exponents may contain r and are a different family. The product-derived exponent N−1 includes r without an oracle or factor label.

Reproduce with python-flint 0.9.0 using `python rough_projection.py`, then replay the stored certificates and output by `python rough_projection.py --verify`. Input-generation and online search times are recorded separately.

| N bits | Mersenne exponent e | k,l | Image group sizes | Width used | Prime construction seconds | Online seconds |
|---:|---:|---|---|---:|---:|---:|
|563|127|2165,3065|433,613|32|0.0031|0.0033|
|2141|521|4193,4361|599,623|32|0.0712|0.0351|
|5171|1279|2387,3291|2387,3291|64|0.5220|0.4546|
|8873|2203|20577,24333|6859,8111|128|32.6712|2.0468|

The largest case required scanning four bands. Each band contains factors within a ratio of two. Its final band was [16384,32768); all three smaller bands had fewer than two prime factors of the required form. Timings for construction include candidate screening and Proth certification. The independently timed Lucas–Lehmer checks are in the JSON.
