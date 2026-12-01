# Signed Residue Geometry and the Public Dedekind Rank

December 1, 2026 · @domthedeveloper

Continuation of the sawtooth cavity and exact cancellation papers (PRs #264, #265, #266 and #270). Complete written proofs of restricted exact identities and algorithms. No claim of priority, formal Lean verification, RSA-280 factorization, or improvement over GNFS.

## 1. Public localized reciprocity and collision ranks

Use the symmetric sawtooth ((z)) = z-floor(z)-1/2 for nonintegers and zero for integers, and the classical Dedekind sum s(a,n) = sum_{x mod n} ((x/n))((ax/n)). Write g=gcd(a,n), a=g a', n=g n'. Group x=r+j n' for 0<=r<n', 0<=j<g. The second sawtooth is independent of j. The distribution identity sum_{j=0}^{g-1} ((r/(g n')+j/g)) = ((r/n')) follows by summing the arithmetic progression (at r=0 the terms pair to zero). Thus s(a,n)=s(a',n'). Applying classical coprime reciprocity to a',n' proves

    12an[s(a,n)+s(n,a)] + 3an - a^2 - n^2 = gcd(a,n)^2.

For positive L<=U<=floor(sqrt(N)), N=pq, p>q distinct primes, set

    G = sum_{a=L}^U (gcd(a,N)-1),
    W = sum_{a=L}^U (12aN[s(a,N)+s(N,a)]+3aN-a^2-N^2-1).

No a in this range is divisible by p. Exactly floor(U/q)-floor((L-1)/q) terms are divisible by q. Calling this number t gives G=(q-1)t, W=(q^2-1)t. Hence G=0 iff the interval contains no multiple of q. If G>0, q=W/G-1, regardless of multiplicity. Under the equal 464-bit width promise for RSA-280, L=2^463, U=floor(sqrt(N))<2^464<=2q, so t=1 and q=isqrt(W+1). Both oracle arguments are public.

For any odd N, the map (x,y)->(u=x-y,v=x+y) is invertible modulo N. The count of x^2=y^2 mod N with u=a fixed is gcd(a,N), since N|av iff N/gcd(a,N)|v. Summing u over the complete residue period gives C(N)=sum_{a mod N} gcd(a,N), the classical gcd-sum function. For distinct odd primes CRT gives C(N)=(2p-1)(2q-1)=4N-2(p+q)+1. The same transformation proves |G_N(a)|^2=N gcd(a,N) for G_N(a)=sum_{x mod N} exp(2 pi i a x^2/N): sum over v of exp(2 pi i a u v/N) is N when N|au and zero otherwise. Thus the localized collision, Fourier and Dedekind formulations share the same exact support. Efficient computation of an individual row (ordinary gcd) does not give an efficient aggregate over exponentially many a.

For the supplied secret-pair Dedekind oracle D_s=s(p,q)+s(q,p), S=p+q satisfies S^2=12ND_s+5N-1. For the even S, adjacent even squares have gap at least 4S-4. A sufficient public approximation error is |D_approx-D_s| < (2 sqrt(N)-1)/(6N), since the resulting squared-sum error is less than 2S-2. The much stronger 1/(4N) bound also suffices, but corresponds to roughly log2(N)+2 fractional bits, not half that many. The near-minimal sufficient precision from the displayed bound is about half the input bits plus a small constant. Neither approximation is supplied by public N alone.

## 2. Mixed-degree rank theorem, without reflection conditions

Let l be a known prime, k>=1, D=l^k, 0<=v<=k, m>=1, gcd(am,l)=1, R an arbitrary integer polynomial, and

    P(x)=c+l^v a x^m (1+l R(x)).

Let A<=B be arbitrary signed integer endpoints and define AP_j(r;A,B)=floor((B-r)/l^j)-floor((A-1-r)/l^j). This counts a residue class including complete target periods if present. A source cylinder is the set 0<=x<D, x=r mod l^h, 0<=h<=k; normalize r to 0<=r<l^h. The rank is the number of (x,y) in that cylinder times [A,B] with P(x)=y mod D. Empty intervals have rank zero.

Theorem. If r is nonzero, write t=valuation_l(r)<h and j=min(k,h+v+(m-1)t). Then the rank is exactly

    l^(j-h) AP_j(P(r);A,B).

If r=0, define H_m={u^m mod l: 1<=u<l}, g=gcd(m,l-1), and T=max(h,ceil((k-v)/m)). The rank is exactly

    l^(k-T) AP_k(c;A,B)
    + sum_{t>=h, v+mt<k} g l^(v+(m-1)t)
        sum_{z in H_m} AP_(v+mt+1)(c+a*l^(v+mt)*z; A,B).

Proof. Write each nonzero x=l^t u with u a unit. Then P(x)-c has valuation min(k,v+mt) modulo D because a and 1+lR are units. When v+mt>=k, the image is c. In the zero cylinder the number of such x is l^(k-max(h,ceil((k-v)/m))). Otherwise put f_t(u)=u^m(1+lR(l^t u)). Its reduction and derivative modulo l are u^m and m u^(m-1), respectively. The derivative is a unit. For each root class modulo l, the binomial expansion at u+j l^s shows exactly one lift to each prescribed compatible image modulo l^(s+1); induction proves the local permutation property. For a target y in the t-stratum, a solution exists iff the unit part (y-c)/(a l^(v+mt)) modulo l belongs to H_m. There are g classes of roots at level one by cyclicity of the finite field unit group. Each lifts uniquely modulo l^(k-v-mt), and each lift has l^(v+(m-1)t) representatives in the full unit source period modulo l^(k-t). This gives the second formula, counting target arithmetic progressions rather than individual offsets. On a nonzero cylinder, u is fixed modulo l^(h-t). The same lifting argument shows that the image is precisely P(r) modulo l^j with equal multiplicity l^(j-h); this remains true if v+mt>=k, since j=k. This proves the first formula.

Taking v=0,h=0 gives the full-period generalization of the reflected monomial result in the supplied research. No target reflection is required, and no target width enters the number of classes. An arbitrary union of complete source cylinders may be summed when disjoint. If E(x)>=0 is constant E_r on each source cylinder, the paired-floor difference floor((P(x)+E(x))/D)-floor(P(x)/D) is the count of y in [-E_r,-1] satisfying P(x)=y mod D; hence variable offsets of this form are handled exactly. A source prefix with whole periods and a short tail can be split accordingly. Arbitrary long incomplete periods or arbitrary varying offsets remain unresolved.

## 3. Signed distribution cancellation across valuations and modulus depths

Represent a rank distribution as a finite set of terms (j,r,w), r normalized modulo l^j, meaning weight w times the indicator of y=r mod l^j. The preceding theorem constructs such terms, even when different polynomials use different coefficient valuations v or source cylinders. To compute a signed difference, subtract weights with identical (j,r), deleting zero weights. For sibling classes at depth j with the same parent r mod l^(j-1), use

    1_[y=r mod l^(j-1)] = sum_{i=0}^{l-1} 1_[y=r+i*l^(j-1) mod l^j].

Proof: the classes on the right are disjoint and exhaust the class on the left. If every sibling has nonzero weight of one sign, subtract their common signed weight of smallest magnitude from each child and add it to the parent. This preserves the pointwise signed distribution and does not create missing children; at least one term is removed. Repeat from depth k downwards; no class is expanded into individual residues. A rank over [A,B] is sum w AP_j(r;A,B) over the remaining terms. An empty signed list certifies equality of the rank functions for every target interval, but only for the source sets represented by the terms. The signed algorithm need not find the globally smallest representation.

Constructed large control: l=2,k=2048, P=2*3*x^295*(1+2R(x)) on odd x, R=[13,-17,9,0,2] in ascending coefficient order. Its output distribution consists of weight 2 on the single class 2 mod 4. The linear comparison Q=x on x=2 mod 4 with weight 2 is exactly the same distribution. The signed merge eliminates all classes without enumerating its 2^2047 odd source positions. This is a structured equality, not an RSA factor search.

## 4. Valuation-matched dyadic reciprocal crossing

For odd N, odd x in [C/2,C], C=2^s, s>=2, write u=C-x, take m odd, and define

    D=C^(m+1),
    A(u)=sum_{j=0}^{m-1} C^(m-j) u^j + 2u^m,
    B(u)=A(u)/2.

The geometric series gives x A(u)-D=(C-2u)u^m, nonnegative. Assume N u^m<C^m, which guarantees N(x A-D)<D. For 1<=t<bitlength(N), M=2^t<N, define y0=N*x^(-1) mod M (least residue). Then

    1_[x divides N] = floor((N*A(u)-y0*D)/(M*D))
                     - floor(((N-M)*A(u)-y0*D)/(M*D)).

Proof: the reciprocal approximation adds a nonnegative error less than 1/(Mx) to each rational (n/x-y0)/M for n=N,N-M. Its fractional part is an integer multiple of 1/(Mx), so the floor is unchanged. The difference counts integers y=y0+Mj with N-M<xy<=N. Every such product is congruent to N mod M, so the only possible product is N, with unique y. The comparison n=N-M is odd, unlike N-1. Dividing both polynomial numerators and denominator by two gives P=N B-y0 D/2, Q=(N-M)B-y0 D/2, modulus K=M D/2. On odd u, B is odd, and its derivative is odd (because m is odd and C/2 is even). It permutes odd classes at every power of two by unique lifting. Therefore both normalized numerator maps have odd valuation, and for each fixed y0 source class they are local permutations of their respective image classes. In particular they agree modulo M if y0 is fixed; complete low-digit cylinders can have exactly equal residue distributions. This does not imply the same for arbitrary short source intervals.

## 5. A cheap exact certificate against natural reindexing, and a factor decoder

Consider u,v odd in the same interval [a,b] subset [0,C/2] of diameter less than C/2. For a modular residue match P(v)=Q(u) mod K, with y0 allowed to depend on the source, reduce modulo T=(C/2)^2. The D/2 terms disappear. Writing H=C/2 and eta=H*m^(-1) mod T, the polynomial satisfies

    B(u) = u^m + H*u^(m-1) (mod T)
         = (u+eta)^m (mod T).

All remaining terms are multiples of C^2/2=2H^2; eta^2 is a multiple of T and m eta=H mod T. The odd power map z->z^m permutes the odd units modulo T, since its inverse exponent is m^(-1) modulo the unit-group exponent (2 when T=4, 2^(log2(T)-2) otherwise). Put lambda=((N-M)N^(-1))^(1/m) mod T. Any match obeys

    v = lambda*u + (lambda-1)*eta (mod T).

Thus the coarse candidate matches can be counted with two Euclidean floor sums, not by scanning. Specifically write u=2i+1, v=2j+1, beta=(lambda-1)eta mod T, and j= lambda*i+(lambda+beta-1)/2 mod T/2; the range of i,j is [floor(a/2),floor((b-1)/2)]. For each i count j as floor((J_hi-lambda*i-b0)/(T/2))-floor((J_lo-1-lambda*i-b0)/(T/2)), and sum via signed Euclidean reciprocity. The result is an upper bound on the true full-modulus match count. Positive coarse matches can be decoded by binary search on the source rank, and then verified modulo K using the full polynomial.

For all t with 2^t>b-a, full congruence directly implies u=v: reduce modulo 2^t (D/2 divisible by 2^t in the RSA constructions), both normalized multipliers agree and are odd, and B permutes odd classes. Equal residues modulo 2^t in the interval must be equal integers. With u=v the y0 terms agree and the difference is exactly M B(u), which has valuation t and cannot vanish modulo K when D/2>1. This analytically excludes all those comparison steps. For smaller tested t, T is divisible by 2^t, so a coarse match also satisfies u=v mod M and the y0 terms agree; checking the full congruence without those terms is valid.

**High-precision sound decoder.** Strengthen the uniform approximation requirement to N*C*b^m<C^m. Suppose an exact full-modulus residue match occurs at two distinct odd coordinates x=C-v and z=C-u within the balanced larger-factor interval, whose maximum is less than twice its minimum. Put e_x=(x A(v)-D)/D and e_z similarly. Then 0<=N C e_x<1 and 0<=N C e_z<1. The full congruence gives an integer K0 with (N A(v)-(N-M) A(u)-(y_x-y_z)D)/(M D)=K0. Multiplying by Mxz and substituting reciprocal errors yields

    N z - (N-M)x - (y_x-y_z+M K0)xz = (N-M)e_z*x - N*e_x*z.

The left side is integral. Both terms on the right are in [0,1), so its absolute value is less than one and it equals zero. In particular x divides Nz. Since x and z are distinct in an interval of ratio less than two, x does not divide z. Therefore x/gcd(x,z)>1 divides N, and gcd(x,N) is nontrivial and proper (x<N). A verified gcd recovers a factor. This is only a sufficient trigger, not a guarantee that any factor produces a matching residue. The absence of matches cannot exclude the underlying factor interval.

## 6. Measured controls and actual challenge sweep

AMD EPYC 9V74, 5 logical CPUs exposed, GCC -O3 -Wall -Wextra -Werror -std=c11, GMP. Python scripts perform independent exact comparisons. Wall times include process startup for the C subprocess benchmark. No measured GNFS comparison or peak RSS.

- 1,600 randomized full/cylinder mixed-degree ranks and 250 variable-offset controls passed. Degree 932, m=928, l=3,k=1000, arbitrary asymmetric target interval [-D//13,D//7+12345], modulus 1,585 bits, band width 1,583 bits: three valuation classes, 0.709 ms, checked against an independent formula. No source positions scanned.
- 1,800 signed unequal-valuation rank comparisons passed, total input terms 5,363, remaining terms 4,281 after signed merge; 143 comparisons had identical distributions. Structured 2,048-bit modulus exponent control: zero remaining classes, 1.73 ms (Python merger only, not whole setup). Unequal-depth sibling cancellation independently tested.
- 2,200 odd-product identities (859 divisor hits), 1,200 affine-overlap comparisons with full-modulus controls, 350 exact rational noncoprime Dedekind identities and 300 localized/full collision comparisons passed. Total 7,700 randomized comparisons across the families, plus structured large controls.
- Actual RSA-280, assume two 464-bit factors. L=floor(sqrt(N))+1, U=min(2^464-1,floor(N/2^463)), midpoint R=floor(sqrt(LU)). C=2^464, T=2^926. Lower and upper half use the least odd m satisfying the sufficient condition, 295 and 227 respectively. For each half 459 comparison steps evaluated by affine counts, 468 more analytically excluded. Lower: two coarse pairs at t=236,243, both fail full match; upper: three coarse pairs at t=72,121,253, all fail full match. Time 1.69 and 1.75 seconds, respectively.
- Entire domain: common m=295,297,441 (last satisfies high-precision factor decoder). For each, 460 explicit steps, 467 analytic exclusions. 11,12,9 coarse matches, respectively; zero full matches, all checked by gcd, no factor. Times 3.22,3.28,2.73 seconds. This is a proof-backed exclusion of exact matches for the specified representations and comparison steps, not an exclusion of the prime factors themselves.

## 7. Costs and remaining problem

T_build=0 and S_index=0 for all these algorithms. Setup includes validation of the prime-power parameters, evaluation of the small residue power image, polynomial coefficient storage, and construction of N,C,m. For a zero cylinder the rank formula takes O(l log m + l(1+k/m)) modular/big-integer arithmetic operations, with bit costs for modulus powers and endpoints; for a nonzero cylinder charge the valuation, modular polynomial evaluation and exponentiation. The C rank prototype implements v=0; the signed Python distribution version supports arbitrary v. Variable offsets require one computation per supplied disjoint source cylinder. Signed merge requires storage for the sparse input terms plus output, and charges every active sibling group and all l children inspected. It does not create missing child classes or scan the represented residues. Arbitrary-precision operand lengths, including powers and output counts, must be charged. The challenge sweep uses O(bitlength(N)) steps, each with modular exponentiation, inverse, exact Euclidean floor sums and, for coarse matches, O(bitlength(N)) rank calls per match plus full polynomial evaluations. All steps and the assumed balanced domain are disclosed. Verification charges independent comparisons and gcds. No reusable hidden factor data or uncharged precomputation.

The remaining obstruction is efficient signed rank computation on incomplete intervals without requiring termwise residue matches or complete cylinders. The localized public Dedekind/Gauss moment W gives an exact target with nonnegative support; a fast aggregate evaluator for it is still missing. None of the measured results gives a new unconditional factoring exponent or solves RSA-280.

Reproduce with:

    gcc -O3 -Wall -Wextra -Werror -std=c11 signed_rank.c -lgmp -o signed_rank
    python3 verify.py
    python3 signed_classes.py
    python3 whole_domain.py

References: Classical Dedekind reciprocity, e.g. R. R. Hall, J. C. Wilson, D. Zagier, Reciprocity formulae for general Dedekind–Rademacher sums, Acta Arithmetica LXXIII.4 (1995); the gcd-sum identity, CRT, finite-field unit cyclicity, Hensel lifting, and Euclidean floor-sum reciprocity are classical. New applications and restrictions are stated explicitly; publication priority is unverified.
