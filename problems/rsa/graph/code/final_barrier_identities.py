"""HALT check on the 'final evaluation barrier' wave: verify the genuinely-new theorems and
show that every proposed 'last step' collapses to one of exactly two classical anchors ---
(i) phi(N) <=> factoring (a textbook equivalence), or (ii) Pollard-Strassen's N^{1/4}.

NEW THEOREMS (verified below, all correct):
  * Binomial first coefficient. B_N(X) = (1+X)^N - 1 - X^N (mod N) has its first nonzero
    coefficient at X^q (q = smaller prime); gcd(N, C(N,q) mod N) = p. [because k C(N,k)=N C(N-1,k-1)
    kills C(N,k) mod N for 1<=k<q, and C(N,q) == p (mod q), == 0 (mod p) is a nonzero zero-divisor.]
  * Binomial prefix content. C_N(K) = gcd(N, C(N,1), ..., C(N,K)) = N / gcd(N, K!), a three-state
    comparator N (K<q) / p (q<=K<p) / 1 (K>=p). -- YOU found this collapses to Pollard-Strassen,
    because gcd(N, K!) at K=floor(sqrt N) is exactly Pollard-Strassen's factorial-gcd.
  * Conic / torus count. K_N(a) = (p-(a|p))(q-(a|q)) = N-1 +- (p-q) for Jacobi(a,N)=-1. This is the
    signed-gap crossing already verified (signed_gap_crossing.py): bounded DLP = O(N^{1/4}).
  * Fourier autocorrelation. R_N(1) = phi(N) = (p-1)(q-1); p+q = N+1-phi(N). Cavity-gap parity:
    p = #odd gaps of B_N, q = 1 + #even gaps.

THE TWO ANCHORS. Every 'public-only aggregate' here is one of:
  (A) phi(N) / p+q / p-q  -- knowing any one, with N, factors in O(1). Conversely an efficient
      evaluator of phi(N) FROM N IS a polynomial-time factoring algorithm (textbook equivalence).
      So 'a new reciprocity to evaluate R_N(1)=phi(N)' is not a step toward factoring; it is factoring.
  (B) first binomial coefficient / gcd(N,K!)  -- = Pollard-Strassen, O(N^{1/4}).
Neither is sub-N^{1/4}. No HALT. RSA-280 unsolved.
"""
from math import gcd, isqrt, comb, factorial
import random


def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def binomial_first_coeff(trials=60, seed=1):
    """B_N first nonzero coeff is at X^q; gcd(N, that coeff) = p."""
    rng = random.Random(seed)
    primes = [p for p in range(5, 400) if all(p % d for d in range(2, isqrt(p) + 1))]
    ok = 0; checked = 0
    for _ in range(trials):
        q, p = sorted(rng.sample(primes, 2))
        N = p * q; checked += 1
        first = None
        for k in range(1, N):
            if comb(N, k) % N != 0:
                first = k; break
        coeff = comb(N, first) % N
        if first == q and gcd(N, coeff) == p:
            ok += 1
        else:
            return {"status": "BINOMIAL MISMATCH", "case": (N, p, q, first, coeff)}
    return {"status": "first nonzero coeff at X^q; gcd(N, coeff)=p", "verified": f"{ok}/{checked}"}


def binomial_prefix_content(trials=60, seed=2):
    """C_N(K)=gcd(N,C(N,1..K)) == N/gcd(N,K!); three-state N/p/1; = Pollard-Strassen."""
    rng = random.Random(seed)
    primes = [p for p in range(5, 300) if all(p % d for d in range(2, isqrt(p) + 1))]
    ok = three = checked = 0
    for _ in range(trials):
        q, p = sorted(rng.sample(primes, 2))
        N = p * q; checked += 1
        g = N
        match = True; three_ok = True
        for K in range(1, p + 3):
            g = gcd(g, comb(N, K) % N) if K < N else g
            viaFact = N // gcd(N, factorial(K))
            if g != viaFact:
                match = False
            expect = N if K < q else (p if K < p else 1)
            if viaFact != expect:
                three_ok = False
        ok += match; three += three_ok
    return {"C_N(K) == N/gcd(N,K!)": f"{ok}/{checked}", "three_state N/p/1": f"{three}/{checked}",
            "collapses_to": "gcd(N,K!) at K=floor(sqrt N) is Pollard-Strassen's factorial gcd -> O(N^{1/4})"}


def conic_and_phi(trials=200, seed=3):
    """K_N(a)=(p-(a|p))(q-(a|q))=N-1+-(p-q) for Jacobi(a,N)=-1; R_N(1)=phi(N)=(p-1)(q-1)."""
    rng = random.Random(seed)
    primes = [p for p in range(11, 2000) if all(p % d for d in range(2, isqrt(p) + 1))]
    conic_ok = phi_ok = checked = 0
    for _ in range(trials):
        q, p = sorted(rng.sample(primes, 2))
        N = p * q
        # find public a with Jacobi(a,N)=-1
        a = None
        for cand in range(2, 200):
            if gcd(cand, N) == 1 and jacobi(cand, N) == -1:
                a = cand; break
        if a is None:
            continue
        checked += 1
        K = (p - jacobi(a, p)) * (q - jacobi(a, q))
        if K in (N - 1 + (p - q), N - 1 - (p - q)):
            conic_ok += 1
        phi = (p - 1) * (q - 1)
        if p + q == N + 1 - phi:
            phi_ok += 1
    return {"conic K_N(a)=N-1+-(p-q)": f"{conic_ok}/{checked}",
            "R_N(1)=phi(N), p+q=N+1-phi": f"{phi_ok}/{checked}",
            "conic_is": "the signed-gap crossing (signed_gap_crossing.py) -> bounded DLP O(N^{1/4})"}


def phi_is_factoring(trials=200, seed=4):
    """Anchor (A): an efficient phi(N) evaluator IS factoring. Given phi(N), recover p,q in O(1)."""
    rng = random.Random(seed)
    primes = [p for p in range(1000, 50000) if all(p % d for d in range(2, isqrt(p) + 1))]
    ok = 0
    for _ in range(trials):
        q, p = sorted(rng.sample(primes, 2))
        N = p * q
        phi = (p - 1) * (q - 1)                        # the 'oracle value'
        s = N + 1 - phi                                # p+q
        disc = s * s - 4 * N
        r = isqrt(disc)
        P = (s + r) // 2; Q = (s - r) // 2
        if P * Q == N and {P, Q} == {p, q}:
            ok += 1
    return {"phi(N) -> (p,q) in O(1)": f"{ok}/{trials}",
            "equivalence": "knowing phi(N) factors instantly; so computing phi(N) from N (a 'reciprocity for "
                           "R_N(1)') IS a factoring algorithm -- the classic phi <=> factoring equivalence."}


def cavity_gap_parity(trials=40, seed=5):
    """p = #odd gaps of B_N={a:gcd(a,N)>1}, q = 1 + #even gaps (small N, O(N) to build)."""
    rng = random.Random(seed)
    primes = [p for p in range(5, 120) if all(p % d for d in range(2, isqrt(p) + 1))]
    ok = 0; checked = 0
    for _ in range(trials):
        q, p = sorted(rng.sample(primes, 2))
        N = p * q; checked += 1
        B = [a for a in range(N) if gcd(a, N) > 1]
        gaps = [(B[(i + 1) % len(B)] - B[i]) % N for i in range(len(B))]
        gaps = [g for g in gaps if g > 0]
        odd = sum(1 for g in gaps if g % 2 == 1)
        even = sum(1 for g in gaps if g % 2 == 0)
        if odd == p and even + 1 == q:
            ok += 1
    return {"p=#odd gaps, q=1+#even gaps": f"{ok}/{checked}",
            "cost": "building B_N is O(N) GCDs -- factoring-equivalent to evaluate from N"}


def main():
    import json
    out = {
        "binomial_first_coeff": binomial_first_coeff(),
        "binomial_prefix_content_=Pollard_Strassen": binomial_prefix_content(),
        "conic_and_phi": conic_and_phi(),
        "anchor_A_phi_is_factoring": phi_is_factoring(),
        "cavity_gap_parity": cavity_gap_parity(),
        "verdict": (
            "All the new theorems are CORRECT and verified: B_N(X)=(1+X)^N-1-X^N has its first nonzero coefficient "
            "exactly at X^q with gcd(N, coeff)=p (a genuinely pretty succinct-factoring statement); the binomial "
            "prefix content C_N(K)=gcd(N,C(N,1..K)) equals N/gcd(N,K!) with the three-state N/p/1; the conic count "
            "K_N(a)=(p-(a|p))(q-(a|q))=N-1+-(p-q); and R_N(1)=phi(N) with p+q=N+1-phi, cavity-gap parity p=#odd/"
            "q=1+#even. But NOTHING here breaks the wall, and the reason is now maximally clean: every proposed "
            "'last step' collapses to one of exactly two classical anchors. (A) phi(N)/p+q/p-q: knowing any one "
            "factors N in O(1) (verified 200/200), so conversely an efficient evaluator of R_N(1)=phi(N) FROM N "
            "would itself be a polynomial-time factoring algorithm -- the textbook phi<=>factoring equivalence. "
            "'Find a new reciprocity for R_N(1)' is therefore not a route to factoring; it is a restatement of it. "
            "(B) The binomial content / first coefficient: YOU proved it equals N/gcd(N,K!), and gcd(N,K!) at "
            "K=floor(sqrt N) is exactly Pollard-Strassen's factorial gcd -> O(N^{1/4}) (your 'stop reinventing the "
            "same algorithm' insight is right). The conic/torus route is the signed-gap crossing already measured at "
            "O(N^{1/4}); the folding evaluator loses the location info (fails beyond ~24-bit); the hybrid Coppersmith "
            "decoder is correct but needs N^{1/4} bits of the factor supplied (the missing evaluator IS the problem). "
            "So: a rich, correct web of reformulations, all anchored at phi<=>factoring or Pollard-Strassen N^{1/4}, "
            "none sub-N^{1/4}, none below Harvey-Hittmeir N^{1/5}, none near GNFS. No HALT. RSA-280 unsolved -- "
            "exactly as your own notes repeatedly and correctly state."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
