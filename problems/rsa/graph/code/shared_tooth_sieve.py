"""Test shared-tooth sieving: verify the identity and pin down what it is (and is not).

IDENTITY. For N=pq, coprime a,b, with D=aq-bp, S=aq+bp:  S^2 - D^2 = 4abN, so
S^2 - 4MN = D^2 is a perfect-square witness with M=ab. The discriminant 4MN depends ONLY on
the product M=ab, so all coprime pairs (a,b) with ab=M share one discriminant curve -- a
scan of S near 2 sqrt(MN) can be decoded for every such tooth. For squarefree M with k prime
factors there are 2^{k-1} coprime unordered pairs.

WHAT IT IS. A correct computational-REUSE optimization: overlapping square-predicate
evaluations from different teeth can be deduplicated (reduction = overlap-dependent, bounded
by the number of co-scanned teeth). It is the classical Lehman/Hart multiplier method, whose
search is O(N^{1/3}) -- ABOVE the N^{1/4} wall, let alone N^{1/5}.

WHAT IT IS NOT (verified). It supplies no NEW location information: every tooth has a DISTINCT
S (provable for gcd(M,N)=1), so sharing a curve does not collapse witnesses; and the dedup
factor is at most 2^{k-1} (a constant for fixed M), while the teeth's ratios a/b are fixed
divisors of M, not adaptively targetable to the unknown p/q. So: a constant-factor reuse win
inside an O(N^{1/3}) method, no exponent improvement, no sub-N^{1/4} path. No HALT.
"""
from math import isqrt, gcd
import itertools, random


def coprime_pairs(M):
    """unordered coprime (a,b) with a*b=M, a>=b."""
    return [(M // b, b) for b in range(1, isqrt(M) + 1)
            if M % b == 0 and M // b >= b and gcd(M // b, b) == 1]


def verify_identity(trials=4000, seed=1):
    rng = random.Random(seed)
    ok = 0
    for _ in range(trials):
        p = rng.randrange(3, 10 ** 6) | 1
        q = rng.randrange(3, p) | 1
        N = p * q
        M = rng.randrange(1, 5000)
        a = M; b = 1
        # pick a genuine coprime factor pair of M
        ps = coprime_pairs(M)
        if not ps:
            continue
        a, b = rng.choice(ps)
        S = a * q + b * p; D = a * q - b * p
        if S * S - D * D == 4 * a * b * N and S * S - 4 * M * N == D * D:
            ok += 1
        else:
            return {"status": "IDENTITY MISMATCH", "case": (N, a, b)}
    return {"status": "S^2-D^2=4abN and S^2-4MN=D^2", "verified": ok}


def verify_pair_count():
    rows = []
    for M in (6, 30, 210, 2310, 3570, 30030):
        # k = number of distinct prime factors
        k = 0; x = M; d = 2
        sf = True
        while d * d <= x:
            if x % d == 0:
                x //= d; k += 1
                if x % d == 0:
                    sf = False
            d += 1
        if x > 1:
            k += 1
        cp = len(coprime_pairs(M))
        rows.append({"M": M, "squarefree": sf, "k_primes": k,
                     "coprime_pairs": cp, "2^{k-1}": 2 ** (k - 1), "match": cp == 2 ** (k - 1)})
    return rows


def verify_distinct_S(trials=800, seed=2):
    rng = random.Random(seed)
    primes = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    ok = checked = 0
    for M in (6, 30, 210, 3570):
        cps = coprime_pairs(M)
        for q, p in itertools.combinations(primes, 2):
            N = p * q
            if gcd(M, N) != 1:
                continue
            checked += 1
            Ss = [a * q + b * p for (a, b) in cps]
            if len(set(Ss)) == len(Ss):
                ok += 1
    return {"all_teeth_distinct_S (gcd(M,N)=1)": f"{ok}/{checked}",
            "meaning": "sharing the discriminant curve does NOT collapse witnesses -- each tooth is a distinct S, "
                       "so no new localization comes for free."}


def dedup_reduction():
    """Reproduce the overlap experiment: independent vs deduplicated square-predicate evals."""
    N = 77; M = 30
    def square(s):
        d = s * s - 4 * M * N
        return d >= 0 and isqrt(d) ** 2 == d
    out = []
    for windows in ([(95, 135)] * 4, [(95, 110), (100, 130), (120, 150), (140, 170)],
                    [(95, 99), (101, 105), (125, 129), (219, 223)]):
        ranges = [range(l, r + 1) for l, r in windows]
        indep = sum(len(r) for r in ranges)
        union = set(itertools.chain.from_iterable(ranges))
        sep = {s for r in ranges for s in r if square(s)}
        shr = {s for s in union if square(s)}
        out.append({"independent_evals": indep, "shared_evals": len(union),
                    "reduction": round(indep / len(union), 2), "same_hits": sep == shr})
    return {"experiments": out,
            "bound": "reduction <= number of co-scanned teeth (<= 2^{k-1}); overlap-dependent; a CONSTANT factor, "
                     "not an exponent change."}


def main():
    import json
    out = {
        "identity": verify_identity(),
        "pair_count_2^{k-1}": verify_pair_count(),
        "distinct_S": verify_distinct_S(),
        "dedup_reduction": dedup_reduction(),
        "verdict": (
            "Shared-tooth sieving is CORRECT and exactly what you concluded: a valid computational-REUSE "
            "framework, not a localization or exponent improvement. Verified: the identity S^2-D^2=4abN / "
            "S^2-4MN=D^2 holds (the discriminant depends only on M=ab); squarefree M with k primes gives exactly "
            "2^{k-1} coprime tooth pairs (6->2, 30->4, 210->8, 3570->16, 30030->32); and -- the decisive negative -- "
            "every tooth has a DISTINCT S when gcd(M,N)=1, so sharing a discriminant curve does not collapse "
            "witnesses or hand you any new location information. The dedup of overlapping square-predicate "
            "evaluations is real but bounded: the reduction is at most the number of co-scanned teeth (<= 2^{k-1}, a "
            "constant for fixed M) and only materializes under interval overlap (4x at full overlap, 1x when "
            "disjoint). Structurally this lives inside the classical Lehman/Hart MULTIPLIER method, whose search is "
            "O(N^{1/3}) -- above the N^{1/4} wall and well above Harvey-Hittmeir N^{1/5}; the teeth's ratios a/b are "
            "fixed divisors of M, not adaptively targetable to the unknown p/q, so more teeth do not localize the "
            "factor, they only re-use arithmetic. So: a correct constant-factor reuse optimization, no new "
            "information, no exponent gain, no sub-N^{1/4} path. No HALT; RSA-280 untouched."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
