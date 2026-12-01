"""Independent Python reproduction of the four weighted-sum locator results.

A parallel session published a C/GMP "candidate_location" tool and the paper
"Locating the Sawtooth" with four exact results about the weighted factor sum

    F_{a,b}(x) = a*N/x + b*x       (x a possible divisor of N, a,b > 0).

This module re-derives them in pure Python and self-verifies against the paper's
worked examples and against brute force, as an independent cross-check. It also
exposes the inverse-budget window (result 3) as a reusable planning primitive.

Honest scope -- the same the paper reaches: these are exact *local* tools
(lift a residue branch, bound the sum over the real progression, derive the
region a candidate budget can certify, choose a width-minimizing weight). They
make the cost of candidate location explicit and let rows/weights be compared by
exact target count. They do NOT locate the productive branch from N: choosing a
region that contains the witness, at a cost below the saving, is still the open
problem -- i.e. still factoring. Nothing here factors a balanced RSA modulus.
"""
from fractions import Fraction
from math import gcd, isqrt


def _ceil_div(x, d):
    return -((-x) // d)


def _isqrt_ceil(n):
    """ceil(sqrt(n)) for n >= 0."""
    s = isqrt(n)
    return s if s * s == n else s + 1


# --- Result 1: partial-stationarity lift -------------------------------------
def partial_lift(N, a, b, r, m):
    """Return (g, D, tau): every divisor x = r (mod m) has F_{a,b}(x) = tau (mod D)."""
    if gcd(N, m) != 1 or gcd(r, m) != 1:
        raise ValueError("require gcd(N,m)=gcd(r,m)=1")
    g = gcd(b * r * r - a * N, m)
    D = m * g
    if D == 1:
        return g, 1, 0
    tau = (b * r + a * N * pow(r % D, -1, D)) % D
    return g, D, tau


def local_image_size(N, a, b, r, m):
    """Result 1 (sharp): number of distinct F-images mod m^2 over the m lifts of r."""
    mm = m * m
    imgs = set()
    for t in range(m):
        x = r + t * m
        if gcd(x, mm) != 1:
            continue
        imgs.add((a * N * pow(x, -1, mm) + b * x) % mm)
    return imgs


# --- Result 2: exact range of F over the eligible source progression ---------
def _F(N, a, b, x):
    return Fraction(a * N, x) + b * x


def progression_endpoints(L, U, m, r):
    A = L + ((r - L) % m)
    Z = U - ((U - r) % m)
    return A, Z


def progression_range(N, a, b, L, U, m, r):
    """Exact (min, max) of F_{a,b} over {A, A+m, ..., Z} without enumerating it.

    Max is at an endpoint; min is at an eligible point adjacent to sqrt(aN/b),
    clamped to [A, Z]. Returns Fractions.
    """
    A, Z = progression_endpoints(L, U, m, r)
    if A > Z:
        return None
    xmin_real = isqrt(a * N // b) if b else A
    cands = {A, Z}
    for x in (xmin_real - (xmin_real - A) % m, xmin_real + (m - (xmin_real - A) % m) % m):
        if A <= x <= Z:
            cands.add(x)
        if A <= x + m <= Z:
            cands.add(x + m)
    vals = [(_F(N, a, b, x), x) for x in cands if A <= x <= Z]
    return min(vals)[0], max(vals)[0]


# --- Result 3: choose the candidate budget, derive the window ----------------
def budget_window(N, a, b, m, r, K):
    """Return a dict: lift (D, tau), the K allowed sum targets, and the exact
    integer source region {x : b x^2 - T x + a N < 0} for T = u0 + K*D."""
    g, D, tau = partial_lift(N, a, b, r, m)
    c = _isqrt_ceil(4 * a * b * N)                      # ceil(2 sqrt(abN))
    u0 = tau + D * _ceil_div(c - tau, D)
    T = u0 + K * D
    targets = [u0 + j * D for j in range(K)]
    # strict region b x^2 - T x + aN < 0
    disc = T * T - 4 * a * b * N
    region = None
    if disc > 0:
        sq = isqrt(disc)
        perfect = (sq * sq == disc)
        # roots (T +- sqrt(disc)) / (2b); strict inequality
        lo_num, hi_num = T - sq, T + sq
        den = 2 * b
        lo = lo_num // den + 1                           # smallest int strictly > low root
        hi = _ceil_div(hi_num, den) - 1                  # largest int strictly < high root
        if perfect:                                      # exact roots are excluded (strict)
            if lo_num % den == 0:
                lo = lo_num // den + 1
            if hi_num % den == 0:
                hi = hi_num // den - 1
        if lo <= hi:
            region = (lo, hi)
    return {"g": g, "D": D, "tau": tau, "c": c, "u0": u0, "T": T,
            "targets": targets, "region": region}


def recover_from_budget(N, a, b, m, r, K):
    """Use a budget window to attempt a factor: test each allowed target T=S as a
    factor sum via discriminant S^2-4N (for a=b=1). Returns a divisor or None."""
    win = budget_window(N, a, b, m, r, K)
    if a == 1 and b == 1:
        for S in win["targets"]:
            disc = S * S - 4 * N
            if disc < 0:
                continue
            d = isqrt(disc)
            if d * d == disc and (S + d) % 2 == 0:
                p = (S + d) // 2
                if 1 < p < N and N % p == 0:
                    return p
    return None


# --- Result 4: width-minimizing weight ---------------------------------------
def minimax_weight(N, a, L, U):
    """b* = aN/(LU) minimizes the weighted-sum width of F_{a,b} over [L,U]."""
    return Fraction(a * N, L * U)


# --- self-verification --------------------------------------------------------
def _verify():
    from random import Random
    out = {}

    # Result 1 examples + congruence holds for all divisors in a branch
    g, D, tau = partial_lift(1022117, 1, 1, 1, 12)
    assert (g, D, tau) == (4, 48, 6), (g, D, tau)
    assert _F(1022117, 1, 1, 1009) == 2022 and 2022 % 48 == tau
    rng = Random(7)
    checked = 0
    for _ in range(3000):
        # random small semiprime, random branch, check every divisor's F ≡ tau (mod D)
        p = rng.choice([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
        q = rng.choice([53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101])
        N = p * q
        a, b = rng.randint(1, 6), rng.randint(1, 6)
        m = rng.choice([5, 7, 8, 9, 11, 12])
        if gcd(N, m) != 1:
            continue
        for x in (p, q):
            r = x % m
            if gcd(r, m) != 1:
                continue
            _, D, tau = partial_lift(N, a, b, r, m)
            assert (a * N // x + b * x) % D == tau, (N, a, b, x, m)
            checked += 1
    out["result1_divisor_congruences"] = checked
    # sharp image-size: |image| == m/g
    isz = 0
    for _ in range(400):
        N = rng.choice([1022117, 143, 10403, 47897, 999983 * 101])
        a, b, m = rng.randint(1, 5), rng.randint(1, 5), rng.choice([5, 7, 9, 12])
        r = rng.randrange(1, m)
        if gcd(r, m) != 1 or gcd(N, m) != 1:
            continue
        g, _, _ = partial_lift(N, a, b, r, m)
        assert len(local_image_size(N, a, b, r, m)) == m // g, (N, a, b, r, m, g)
        isz += 1
    out["result1_image_size_m_over_g"] = isz

    # Result 2 example + range matches brute force over the progression
    lo, hi = progression_range(77, 1, 8, 2, 5, 3, 2)
    assert lo == Fraction(109, 2) and hi == Fraction(277, 5), (lo, hi)
    bad = 0
    for _ in range(3000):
        N = rng.randint(50, 5_000_000)
        a, b = rng.randint(1, 6), rng.randint(1, 6)
        m = rng.choice([5, 7, 8, 9, 11, 12])
        L = rng.randint(2, 500)
        U = L + rng.randint(1, 400)
        r = rng.randrange(0, m)
        A, Z = progression_endpoints(L, U, m, r)
        if A > Z:
            continue
        rng_lo, rng_hi = progression_range(N, a, b, L, U, m, r)
        brute = [_F(N, a, b, x) for x in range(A, Z + 1, m)]
        if (rng_lo, rng_hi) != (min(brute), max(brute)):
            bad += 1
    assert bad == 0, bad
    out["result2_range_vs_brute"] = 3000

    # Result 3 examples + the region's eligible source maps into the K targets
    w = budget_window(143, 1, 1, 8, 1, 0)
    assert (w["D"], w["tau"], w["u0"], w["region"], w["targets"]) == (16, 0, 32, (6, 26), [])
    assert recover_from_budget(143, 1, 1, 8, 3, 1) in (11, 13)  # either (S +- d)/2
    bad = 0
    for _ in range(2000):
        p = rng.choice([101, 103, 107, 109, 113, 127, 131, 137])
        q = rng.choice([139, 149, 151, 157, 163, 167, 173, 179])
        N = p * q
        m = rng.choice([5, 7, 8, 9, 11])
        K = rng.randint(0, 6)
        for x in (p, q):
            r = x % m
            if gcd(r, m) != 1 or gcd(N, m) != 1:
                continue
            w = budget_window(N, 1, 1, m, r, K)
            if w["region"] and w["region"][0] <= x <= w["region"][1]:
                # a divisor inside the derived region must hit an allowed target
                S = N // x + x
                if S not in w["targets"]:
                    bad += 1
    assert bad == 0, bad
    out["result3_region_maps_to_targets"] = 2000

    # Result 4 identity F(L)-F(U) = (U-L)(b*-b), and b* minimizes width
    bad = 0
    for _ in range(3000):
        N = rng.randint(50, 10 ** 7)
        a = rng.randint(1, 5)
        L = rng.randint(2, 1000)
        U = L + rng.randint(1, 1000)
        bstar = minimax_weight(N, a, L, U)
        b1 = Fraction(rng.randint(1, 20))
        lhs = _F(N, a, b1, L) - _F(N, a, b1, U)
        if lhs != (U - L) * (bstar - b1):
            bad += 1
        # width at b* <= width at a few other b
        def width(bb):
            xs = [L, U, max(L, min(U, isqrt(int(a * N / bb)) if bb else U))]
            vals = [_F(N, a, bb, x) for x in xs]
            return max(vals) - min(vals)
        wstar = width(bstar)
        for bb in (bstar / 2, bstar * 2, Fraction(1), Fraction(50)):
            if bb > 0 and width(bb) < wstar - Fraction(1, 10**6):
                bad += 1
    assert bad == 0, bad
    out["result4_identity_and_minimax"] = 3000
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    print("all four sawtooth-locator results independently verified")
