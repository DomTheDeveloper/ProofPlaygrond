"""Testing shared-tooth sieving honestly -- what the shared curve does and does NOT buy.

Reproduces and verifies the research-thread experiments, including the key
LIMITATION: the teeth of one multiplier M=ab sit on the same discriminant curve
S^2 - D^2 = 4MN but at DISTINCT S coordinates, so sharing the curve is NOT sharing
the evaluation -- the only computational reuse is the OVERLAP of the S-scan
windows. This corrects the earlier "one scan covers d(M) centers" phrasing.

Verified claims:
  (1) identity S^2 - D^2 = 4MN across thousands of configs;
  (2) a squarefree M with k prime factors has exactly 2^{k-1} unordered coprime
      coefficient pairs (so M=3570=2.3.5.7.17 gives 16, not 5);
  (3) DISTINCT-WITNESS THEOREM: if gcd(M,N)=1, distinct coprime pairs give
      distinct S (proof below) -- the curve does not collapse witnesses;
  (4) the reuse benefit = window overlap (4x / 1.43x / 1x for complete / partial /
      disjoint windows), and is exactly duplicate-evaluation elimination, not new
      localization information.

Proof of (3): pairs (a,b),(a',b') with ab=a'b'=M and aq+bp=a'q+b'p have {aq,bp}
and {a'q,b'p} equal in sum (S) and product (abN = a'b'N = MN), hence equal as
unordered pairs. Either (a,b)=(a',b'), or the swap aq=b'p, bp=a'q; but aq=b'p with
gcd(M,N)=1 forces p|q (since gcd(p,a)=1), impossible for distinct primes. []
"""
from math import gcd, isqrt
import itertools


def coprime_pairs(M):
    """Unordered pairs (a,b), a>=b, ab=M, gcd(a,b)=1."""
    out = []
    b = 1
    while b * b <= M:
        if M % b == 0:
            a = M // b
            if a >= b and gcd(a, b) == 1:
                out.append((a, b))
        b += 1
    return out


def square_pred(S, M, N):
    delta = S * S - 4 * M * N
    return delta >= 0 and isqrt(delta) ** 2 == delta


if __name__ == "__main__":
    import json

    report = {}
    primes = [11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

    # (1) identity + (3) distinct witnesses, across M families
    Ms = [6, 30, 210, 3570]
    id_checks = 0
    id_fail = 0
    distinct_all = True
    pair_counts = {}
    for M in Ms:
        pairs = coprime_pairs(M)
        pair_counts[M] = len(pairs)
        for q, p in itertools.combinations(primes, 2):
            N = p * q
            Ss = []
            for a, b in pairs:
                S, D = a * q + b * p, a * q - b * p
                if S * S - D * D != 4 * M * N or S * S - 4 * M * N != D * D:
                    id_fail += 1
                id_checks += 1
                Ss.append(S)
            if len(set(Ss)) != len(Ss) and gcd(M, N) == 1:
                distinct_all = False
    report["identity"] = {"checks": id_checks, "failures": id_fail}
    report["distinct_witness_theorem_holds"] = distinct_all

    # (2) 2^{k-1} coprime pairs for squarefree M
    def k_of(M):
        k, d, m = 0, 2, M
        while d * d <= m:
            if m % d == 0:
                k += 1
                while m % d == 0:
                    m //= d
            d += 1
        if m > 1:
            k += 1
        return k
    pow_rows = {str(M): {"pairs": pair_counts[M], "2^(k-1)": 2 ** (k_of(M) - 1),
                         "k": k_of(M)} for M in Ms}
    report["coprime_pair_count"] = pow_rows
    report["pair_count_matches_2^(k-1)"] = all(
        pair_counts[M] == 2 ** (k_of(M) - 1) for M in Ms)

    # (4) reuse = window overlap (predicate-evaluation counts), N=77, M=30
    N, M = 77, 30
    def reuse(windows):
        ranges = [range(l, r + 1) for l, r in windows]
        independent = sum(len(r) for r in ranges)
        union = set(itertools.chain.from_iterable(ranges))
        sep = {s for r in ranges for s in r if square_pred(s, M, N)}
        shared = {s for s in union if square_pred(s, M, N)}
        assert sep == shared                      # identical hits either way
        return {"independent_evals": independent, "shared_evals": len(union),
                "reduction_x": round(independent / len(union), 2),
                "hits": sorted(shared)}
    report["overlap_reuse"] = {
        "complete_overlap": reuse([(95, 135)] * 4),
        "partial_overlap": reuse([(95, 110), (100, 130), (120, 150), (140, 170)]),
        "disjoint": reuse([(95, 99), (101, 105), (125, 129), (219, 223)])}

    report["honest_verdict"] = (
        "Shared-tooth sieving is a computational-REUSE framework: it eliminates "
        "duplicate square-predicate evaluations where S-scan windows OVERLAP "
        "(4x/1.43x/1x for complete/partial/disjoint). It is NOT witness collapse: "
        "distinct coprime pairs of one multiplier have distinct S (gcd(M,N)=1), so "
        "the shared curve does not merge teeth. Reuse != new location information "
        "(unlike HILO/DIST). The earlier 'one scan covers d(M) centers' is "
        "corrected: a scan covers the teeth whose S lands in its window; "
        "highly-composite M helps because denser ratios a/b make a good (small-D) "
        "tooth more likely, not because witnesses merge. No localization or "
        "asymptotic improvement; still Lehman/Hart O(N^{1/3}).")

    report["all_ok"] = bool(id_fail == 0 and distinct_all
                            and report["pair_count_matches_2^(k-1)"]
                            and report["overlap_reuse"]["complete_overlap"]["reduction_x"] > 3.5
                            and report["overlap_reuse"]["disjoint"]["reduction_x"] == 1.0)
    print(json.dumps(report, indent=1))
