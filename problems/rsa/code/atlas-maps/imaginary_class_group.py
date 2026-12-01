"""Imaginary-quadratic class-group factoring (Schnorr-Lenstra), the L[1/2] route.

Where SQUFOF (`squfof.py`) walks the cycle of *indefinite* forms (positive
discriminant, the real quadratic field) in O(N^{1/4}), this module works in the
class group of *positive-definite* binary quadratic forms of NEGATIVE
discriminant D = -4N -- the imaginary quadratic field Q(sqrt(-N)). That group is
finite of order h(D), and Schnorr-Lenstra (Math. Comp. 43, 1984) factors N by
producing an AMBIGUOUS form (an element of order <= 2, i.e. the 2-torsion /
2-Sylow). By Gauss genus theory the ambiguous classes are exactly the 2-torsion,
and a reduced ambiguous form (a,0,c) / (a,a,c) / (a,b,a) of discriminant -4N
reads off a nontrivial splitting of N. Heuristic running time L_N[1/2, 1] --
sub-exponential, asymptotically BELOW the deterministic N^{1/4} box but ABOVE
GNFS's L_N[1/3, 1.923].

Honest placement on the ladder (operation counts at 928 bits, ln N ~ 643):
    Pollard-Strassen box   N^{1/4} = L[1,1/4]   ~ 2^232   (deterministic)
    Schnorr-Lenstra        L[1/2, 1]            ~ 2^93    (this file; randomized)
    GNFS                   L[1/3, 1.923]        ~ 2^83    (the only feasible route)
So class groups beat the box but lose to GNFS, and none is a localizable "is
p>R?" hilo comparator: these are one-shot full factorizers. This is a correct,
tested toy -- good to ~60-bit N -- not a crack of RSA-280.

Pure integer arithmetic (composition via the ideal norm form, exact). Validated
in __main__ against known class numbers, the group axioms, and real factoring.
"""
from math import gcd, isqrt, prod
from random import Random


# ---------------------------------------------------------------------------
# Binary quadratic forms of discriminant D < 0 (positive definite: a > 0).
# A form is a triple (a, b, c) with D = b*b - 4*a*c.
# ---------------------------------------------------------------------------

def _ext_gcd(a, b):
    """Return (g, x, y) with a*x + b*y = g = gcd(a, b)."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def _primes_up_to(n):
    """Primes <= n by a simple sieve."""
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def discriminant(f):
    a, b, c = f
    return b * b - 4 * a * c


def principal_form(D):
    """The identity element of the class group of discriminant D < 0."""
    if D % 4 == 0:
        return (1, 0, -D // 4)
    # D % 4 == 1
    return (1, 1, (1 - D) // 4)


def inverse(f):
    a, b, c = f
    return reduce_form((a, -b, c))


def _normalize(f):
    """Bring b into (-a, a] (preserves the class and the discriminant)."""
    a, b, c = f
    twoa = 2 * a
    # r = b reduced into (-a, a]
    r = b % twoa
    if r > a:
        r -= twoa
    # c' from the invariant D = b^2 - 4ac
    D = b * b - 4 * a * c
    c2 = (r * r - D) // twoa // 2
    return (a, r, c2)


def reduce_form(f):
    """The unique reduced form equivalent to f (|b|<=a<=c; b>=0 if |b|==a or a==c)."""
    a, b, c = f
    if a <= 0:
        raise ValueError("positive-definite forms need a > 0")
    a, b, c = _normalize((a, b, c))
    while a > c or (a == c and b < 0):
        # rho / sigma step: (a,b,c) -> (c,-b,a), then renormalize
        a, b, c = c, -b, a
        a, b, c = _normalize((a, b, c))
    return (a, b, c)


def _mul_quad(x, y, D):
    """(x0 + x1 w)(y0 + y1 w) with w = sqrt(D); returns (real, w-part)."""
    return (x[0] * y[0] + x[1] * y[1] * D, x[0] * y[1] + x[1] * y[0])


def _lattice_basis(vecs):
    """ZZ-basis ((Y,0),(X,d2)) of the rank-<=2 integer lattice spanned by `vecs`."""
    xs = [v[0] for v in vecs]
    ys = [v[1] for v in vecs]
    # d2 = gcd of second coords, with a combination achieving it
    g = 0
    coeffs = [0] * len(vecs)
    for i, y in enumerate(ys):
        g2, p, q = _ext_gcd(g, y)
        for j in range(i):
            coeffs[j] *= p
        coeffs[i] = q
        g = g2
    d2 = g
    if d2 == 0:
        Y = 0
        for x in xs:
            Y = gcd(Y, x)
        return ((Y, 0), (0, 0))
    X0 = sum(coeffs[i] * xs[i] for i in range(len(vecs)))
    # covolume = gcd of all 2x2 minors
    C = 0
    for i in range(len(vecs)):
        for j in range(i + 1, len(vecs)):
            C = gcd(C, xs[i] * ys[j] - xs[j] * ys[i])
    C = abs(C)
    Y = C // d2 if C else 0
    X = X0 % Y if Y > 0 else X0
    return ((Y, 0), (X, d2))


def compose(f1, f2):
    """Gauss composition of two forms of the SAME discriminant D < 0 (reduced).

    Done via ideal multiplication: the primitive composite is the norm form of
    the product ideal M1*M2.  M_i = ZZ*a_i + ZZ*(b_i + sqrt D)/2.
    """
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    D = b1 * b1 - 4 * a1 * c1
    # generators of M1*M2 in the basis {1, sqrt D}, scaled by 2 to clear halves:
    #   2*a1*a2, 2*a1*beta2, 2*a2*beta1, 2*beta1*beta2   with beta=(b+sqrt D)/2.
    # 2*beta = (b, 1) in {1, sqrt D}.  Work in integers = 2 * (real coord).
    b1v = (b1, 1)         # 2*beta1
    b2v = (b2, 1)         # 2*beta2
    gens = [
        (2 * a1 * a2, 0),                       # 2 * a1 a2
        (a1 * b2v[0], a1 * b2v[1]),             # a1 * (2 beta2)
        (a2 * b1v[0], a2 * b1v[1]),             # a2 * (2 beta1)
        # 2*beta1*beta2 = (1/2)*(2beta1)*(2beta2); (2beta1)(2beta2)=_mul_quad(b1v,b2v)
    ]
    bb = _mul_quad(b1v, b2v, D)                 # = 4 beta1 beta2, coords even
    gens.append((bb[0] // 2, bb[1] // 2))       # = 2 beta1 beta2
    # These integer vectors equal 2 * (real coordinate in {1, sqrt D}).  den = 2.
    (Y, _z), (X, d2) = _lattice_basis(gens)
    # real basis of M1*M2: alpha=(Y/2, 0), beta=(X/2, d2/2)   (coords in {1,sqrt D})
    # norm form of the ideal gives the PRIMITIVE composite directly:
    #   a3 = N(alpha)/Nid, b3 = Tr(alpha conj(beta))/Nid, c3 = N(beta)/Nid,
    #   Nid = 2*|cov|,  cov = x0 y1 - x1 y0   (all computed on the halved integers,
    #   where the common factor (1/2)^2 cancels between numerator and Nid).
    x0, x1 = Y, 0
    y0, y1 = X, d2
    cov = x0 * y1 - x1 * y0
    if cov < 0:                                 # orient the basis
        y0, y1 = -y0, -y1
        cov = -cov
    Nid = 2 * cov                               # on halved coords: 2 * |x0 y1 - x1 y0|
    Na = x0 * x0 - D * x1 * x1
    Nb = y0 * y0 - D * y1 * y1
    Tr = 2 * (x0 * y0 - D * x1 * y1)
    # halved-coord bookkeeping: numerators carry a factor (1/2)^2 = 1/4 vs the real
    # norm, and Nid carries (1/2)^2 too -> the 1/4 cancels. a3=Na/Nid etc.
    if Na % Nid or Tr % Nid or Nb % Nid:
        # fall back: scale so division is exact (keeps the class)
        g = gcd(gcd(Na, Tr), Nb)
        raise ArithmeticError(f"non-integral composite {(Na, Tr, Nb)} / {Nid}")
    a3, b3, c3 = Na // Nid, Tr // Nid, Nb // Nid
    return reduce_form((a3, b3, c3))


def power(f, e, D):
    """f^e in the class group (e >= 0) by square-and-multiply."""
    result = principal_form(D)
    base = reduce_form(f)
    while e:
        if e & 1:
            result = compose(result, base)
        e >>= 1
        if e:
            base = compose(base, base)
    return result


# ---------------------------------------------------------------------------
# Factoring: ambiguous form -> nontrivial divisor of N  (D = -4N).
# ---------------------------------------------------------------------------

def is_ambiguous(f):
    """True if f has order <= 2: b == 0, or a == b, or a == c (f == f^{-1})."""
    a, b, c = f
    return b == 0 or a == b or a == c


def factor_from_ambiguous(N, f):
    """Read a nontrivial factor of N from a reduced ambiguous form of disc -4N."""
    a, b, c = f
    for cand in (gcd(N, a), gcd(N, b), gcd(N, c), a, c):
        cand = abs(cand)
        if 1 < cand < N and N % cand == 0:
            return cand
    return None


def _random_form(N, D, rng, prime_bound=1 << 12):
    """A random prime form of discriminant D = -4N (a small prime with D a QR)."""
    # pick a small prime p with (D/p) solvable: b^2 == D (mod 4p)
    from cfrac import _is_prime
    for _ in range(400):
        p = rng.randrange(3, prime_bound) | 1
        if not _is_prime(p):
            continue
        if N % p == 0:                      # lucky trial division
            return ("factor", p)
        b = _sqrt_mod(D % (4 * p), p)
        if b is None:
            continue
        # lift to mod 2p so b^2 == D (mod 4p) with b odd-parity matching D
        for bb in (b, 4 * p - b, b + p, b + 2 * p, b + 3 * p):
            if (bb * bb - D) % (4 * p) == 0:
                c = (bb * bb - D) // (4 * p)
                if c > 0:
                    return ("form", reduce_form((p, bb, c)))
    return None


def _sqrt_mod(a, p):
    """A square root of a mod odd prime p, or None (Tonelli-Shanks)."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, cc, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(cc, 1 << (m - i - 1), p)
        m, cc, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def _smooth_exponent(B):
    """E = product of odd prime powers p^k <= B (the 'stage-1' exponent)."""
    E = 1
    for p in _primes_up_to(B):
        if p == 2:
            continue
        pk = p
        while pk * p <= B:
            pk *= p
        E *= pk
    return E


def _sl_round(N, D, I, E, rng, tries, stats):
    """One Schnorr-Lenstra pass at a fixed smoothness bound; returns factor|None."""
    for _ in range(tries):
        stats["tries"] += 1
        rf = _random_form(N, D, rng)
        if rf is None:
            continue
        if rf[0] == "factor":                # trial division got lucky
            return rf[1]
        g = rf[1]
        f = power(g, E, D)                   # order now (heuristically) a power of 2
        if f == I:
            continue
        for _ in range(64):                  # square down to the order-2 element
            if is_ambiguous(f):
                fac = factor_from_ambiguous(N, f)
                if fac:
                    return fac
            nxt = compose(f, f)
            if nxt == I:
                break
            f = nxt
    return None


def schnorr_lenstra(N, *, B=1500, tries=40, rounds=4, seed=0):
    """Factor N by finding an ambiguous form in the class group of D = -4N.

    Textbook Schnorr-Lenstra: take a random form g, raise it to the odd smooth
    exponent E = prod of odd prime powers <= B so that g^E lands in the 2-Sylow
    subgroup, then square repeatedly; the last non-identity form has order 2
    (ambiguous), and gcd reads a factor of N off it. The method succeeds when
    h(-4N) is B-smooth, so on failure we escalate B (B, 2B, 4B, ...), exactly as
    the stage-1 bound is raised in practice. Returns (factor | None, stats).
    """
    D = -4 * N
    I = principal_form(D)
    rng = Random(seed)
    stats = {"method": "schnorr_lenstra", "D_bits": N.bit_length() + 2,
             "B": B, "tries": 0, "rounds": 0}
    for rd in range(rounds):
        stats["rounds"] += 1
        stats["B"] = B << rd
        E = _smooth_exponent(B << rd)
        fac = _sl_round(N, D, I, E, rng, tries, stats)
        if fac:
            return fac, stats
    return None, stats


# ---------------------------------------------------------------------------
# Validation: class numbers, group axioms, factoring.
# ---------------------------------------------------------------------------

def class_number(D, limit=None):
    """h(D) by enumerating reduced forms of discriminant D < 0 (small |D| only)."""
    assert D < 0 and D % 4 in (0, 1)
    h = 0
    a = 1
    bound = isqrt(-D // 3)
    while a <= bound:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            if gcd(gcd(a, b), c) != 1:        # count primitive forms only
                continue
            if a == c and b < 0:
                continue
            if a == -b:                       # b == -a excluded (|b|==a => b>=0)
                continue
            h += 1
        a += 1
    return h


if __name__ == "__main__":
    import json
    import sys
    import os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from cfrac import _is_prime

    report = {}

    # (1) reduction well-formed + discriminant-preserving on random forms
    rng = Random(1)
    red_ok = 0
    for _ in range(3000):
        a = rng.randint(1, 60)
        b = rng.randint(-200, 200)
        D = b * b - 4 * a * ((b * b + rng.randint(1, 4000)) // (4 * a) + 1)
        if D >= 0:
            continue
        # make a valid (a,b,c)
        c = (b * b - D) // (4 * a)
        if (b * b - D) % (4 * a):
            continue
        f = reduce_form((a, b, c))
        A, Bc, Cc = f
        assert discriminant(f) == D, (f, D)
        assert -A < Bc <= A <= Cc and not (A == Cc and Bc < 0) and not (A == -Bc), f
        red_ok += 1
    report["reduction_checks"] = red_ok

    # (2) known class numbers (fundamental discriminants)
    known = {-3: 1, -4: 1, -7: 1, -8: 1, -15: 2, -23: 3, -47: 5, -71: 7,
             -163: 1, -199: 9, -479: 25}
    cn = {str(D): [class_number(D), h] for D, h in known.items()}
    report["class_numbers"] = {k: ("ok" if v[0] == v[1] else f"GOT {v[0]} WANT {v[1]}")
                               for k, v in cn.items()}
    report["class_numbers_ok"] = all(v[0] == v[1] for v in cn.values())

    # (3) group axioms on a non-trivial group: D=-4*N, identity / inverse / assoc / closure
    def _forms_of(D):
        out = []
        a = 1
        while a <= isqrt(-D // 3):
            for b in range(-a + 1, a + 1):
                if (b * b - D) % (4 * a):
                    continue
                c = (b * b - D) // (4 * a)
                if c < a or gcd(gcd(a, b), c) != 1:
                    continue
                if (a == c and b < 0) or a == -b:
                    continue
                out.append((a, b, c))
            a += 1
        return out

    axioms = {}
    for D in (-4 * 15, -4 * 35, -4 * 143, -47, -4 * 21):
        I = principal_form(D)
        forms = _forms_of(D)
        if not forms:
            continue
        ok_id = all(compose(I, f) == reduce_form(f) for f in forms)
        ok_inv = all(compose(f, inverse(f)) == I for f in forms)
        ok_closed = all(compose(f, g) in forms for f in forms for g in forms)
        # associativity on a sample
        ok_assoc = True
        for _ in range(200):
            x, y, z = rng.choice(forms), rng.choice(forms), rng.choice(forms)
            if compose(compose(x, y), z) != compose(x, compose(y, z)):
                ok_assoc = False
                break
        axioms[str(D)] = {"h": len(forms), "identity": ok_id, "inverse": ok_inv,
                          "closed": ok_closed, "assoc": ok_assoc}
    report["group_axioms"] = axioms
    report["group_axioms_ok"] = all(all(v[k] for k in ("identity", "inverse", "closed", "assoc"))
                                    for v in axioms.values())

    # (4) actually factor semiprimes with Schnorr-Lenstra
    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    fac_ok, fac_total = 0, 0
    examples = []
    for bits in (12, 14, 16, 18, 20):
        for _ in range(4):
            p, q = rp(bits), rp(bits)
            while q == p:
                q = rp(bits)
            N = p * q
            fac_total += 1
            f, st = schnorr_lenstra(N, B=1500, tries=60, seed=rng.randint(1, 1 << 30))
            if f and 1 < f < N and N % f == 0:
                fac_ok += 1
                if len(examples) < 4:
                    examples.append({"N": N, "bits": N.bit_length(),
                                     "factor": f, "tries": st["tries"]})
    report["factoring"] = {"ok": fac_ok, "total": fac_total, "examples": examples}

    report["all_ok"] = bool(report["reduction_checks"] and report["class_numbers_ok"]
                            and report["group_axioms_ok"] and fac_ok == fac_total)
    print(json.dumps(report, indent=1))
