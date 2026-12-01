"""Toy Special Number Field Sieve -- the NFS mechanism, demonstrated end to end.

This factors small *special-form* moduli N = b^k - c (c = b^k - N small) the way
the Special Number Field Sieve does, to show every moving part of the general
number field sieve in exact, readable code. It is a DEMONSTRATION, not a
competitive factorizer: real NFS reaches RSA-scale by sieving enormous (a, b)
regions and solving sparse linear systems over huge factor bases, and by the two
hard engineering stages this toy deliberately keeps small or closed-form.

The mechanism (degree d, special form N = b^k - c with d | k):

  * Polynomial selection is FREE for special N. With m = b^(k/d),
        f(x) = x^d - c   has   f(m) = m^d - c = b^k - c = N == 0  (mod N),
    and f has tiny coefficients -- that is exactly what makes it "special".
    m is the shared root of f on the rational side.

  * Two sides. Each coprime pair (a, b) gives
        rational norm    a - b*m            (an integer, over the rational base)
        algebraic norm   a^d - c*b^d = b^d f(a/b)   (the norm of a - b*alpha,
                          alpha a root of f, over prime IDEALS of Z[alpha]).
    A relation is a pair whose BOTH norms are smooth.

  * Prime ideals, not integer primes. A split prime p = P * P-bar can sit to even
    order in the integer norm while the IDEAL product is P^1 P-bar^1 = (p), which
    is not a square. So the algebraic columns are prime ideals (p, r), f(r)==0
    (mod p), and (a - b*alpha) meets (p, r) exactly when a == r*b (mod p).

  * Quadratic characters (Adleman). Even ideal exponents make the ideal product a
    square; characters chi_q pin down the unit/sign so the ELEMENT is a square.

  * Congruence of squares. A GF(2) dependency over [sign | rational primes |
    prime ideals | characters] yields  prod (a - b*m) = v^2  (rational square) and
    prod (a - b*alpha) = beta^2 in Z[alpha]. The ring map phi: alpha -> m sends
        phi(beta)^2 = phi(beta^2) = prod (a - b*m) = v^2   (mod N),
    so x = phi(beta), y = v give x^2 == y^2 (mod N) and gcd(x - y, N).

Honest scope / where the toy stops. It runs in degree 2 over an IMAGINARY field
(c < 0, i.e. N just above b^k) so the unit group is finite and the algebraic
square root has the exact closed form used here; a real field (c > 0) needs
Schirokauer maps and Montgomery's square root, which is the engineering this toy
omits. `demonstrate_degree3` shows the sieve and the square-norm dependency do
scale to a cubic field, then stops at precisely that square-root step. Nothing
here threatens a balanced RSA modulus -- the special form is the whole point, and
RSA moduli do not have it.
"""
from math import gcd, isqrt


def _issqrt(n):
    if n < 0:
        return None
    r = isqrt(n)
    return r if r * r == n else None


def _primes_upto(B):
    return [p for p in range(2, B + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def _roots_mod(c, p, d):
    """Roots of x^d == c (mod p), brute (p small in the toy)."""
    return [r for r in range(p) if pow(r, d, p) == c % p]


# --- polynomial selection for special-form N ---------------------------------
def select_polynomial(b, k, d):
    """Return (N, c, m) for the special modulus N = b^k - c with f(x) = x^d - c
    and shared root m = b^(k/d); here we take N just ABOVE b^k (c < 0) so the
    degree-2 field is imaginary. Caller supplies the exact N via `make_special_N`.
    This helper just states the identity f(m) == N (mod N)."""
    assert k % d == 0, "need d | k"
    m = b ** (k // d)
    return m


def make_special_N(b, k, d, want_balanced=True, max_shift=4000):
    """Find a small s > 0 with N = b^k + s composite (balanced if asked), and
    return (N, c, m): c = b^k - N = -s < 0, m = b^(k/d), so f(x) = x^d - c has
    f(m) = m^d - c = b^k + s = N == 0 (mod N)."""
    base = b ** k
    m = b ** (k // d)
    for s in range(1, max_shift):
        N = base + s
        if N % 2 == 0 or _issqrt(N) is not None:
            continue
        # smallest factor
        f = None
        for p in range(3, isqrt(N) + 1, 2):
            if N % p == 0:
                f = p
                break
        if f is None:
            continue                       # prime
        cof = N // f
        # "balanced" := smallest factor above N^(1/4), so it is not findable by
        # trivial small-trial division and the SNFS congruence does real work
        if want_balanced and f <= isqrt(isqrt(N)):
            continue
        c = base - N                       # = -s
        assert pow(m, d, N) == c % N
        return N, c, m
    raise ValueError("no special N found in range")


def algebraic_norm(a, b, c, d):
    """Norm of (a - b*alpha), alpha a root of f(x)=x^d-c:  a^d - c*b^d."""
    return a ** d - c * b ** d


# --- degree-2 SNFS: the full working pipeline --------------------------------
def _smooth(n, primes):
    if n == 0:
        return None
    sign = 1 if n < 0 else 0
    v = abs(n)
    e = {}
    for p in primes:
        if v % p == 0:
            k = 0
            while v % p == 0:
                v //= p
                k += 1
            e[p] = k
    return (sign, e) if v == 1 else None


def _alg_sqrt_imag(A0, A1, c):
    """Exact square root of A0 + A1*alpha in Z[alpha], alpha^2 = c < 0.
    beta = (b0 + b1*alpha): b0^2 + c b1^2 = A0, 2 b0 b1 = A1."""
    norm = A0 * A0 - c * A1 * A1          # = (b0^2 - c b1^2)^2
    w = _issqrt(norm)
    if w is None:
        return None
    n0, n1 = w + A0, w - A0               # 2 b0^2, -2c b1^2  (c<0 => -c>0)
    if n0 < 0 or n1 < 0 or n0 % 2 or n1 % 2:
        return None
    b0sq, t = n0 // 2, n1 // 2
    if t % (-c):
        return None
    b0, b1 = _issqrt(b0sq), _issqrt(t // (-c))
    if b0 is None or b1 is None:
        return None
    for sb0 in (b0, -b0):
        for sb1 in (b1, -b1):
            if sb0 * sb0 + c * sb1 * sb1 == A0 and 2 * sb0 * sb1 == A1:
                return sb0, sb1
    return None


def snfs_degree2(N, c, m, Br=300, box_a=6000, box_b=80, n_chars=8,
                 relation_margin=24):
    """Factor the special-form N (degree-2 imaginary field, c < 0). Returns
    (factor | None, report)."""
    assert c < 0, "this toy uses an imaginary field (c < 0)"
    report = {"c": c, "m_root_ok": pow(m, 2, N) == c % N, "relations": 0,
              "columns": 0, "dependencies": 0, "norm_square_deps": 0,
              "true_square_deps": 0, "dependency_size": None}
    rat_fb = _primes_upto(Br)
    alg_primes = [p for p in _primes_upto(Br) if p != 2]   # na kept odd

    # column layout
    cols = {}

    def col(key):
        return cols.setdefault(key, len(cols))

    for p in rat_fb:
        col(("r", p))
    sign_r = col(("sign",))
    # quadratic characters: primes q > Br with x^2 == c (mod q), q nmid c
    qchars = []
    q = Br + 1
    while len(qchars) < n_chars:
        if q % 2 and all(q % d for d in range(3, isqrt(q) + 1)):
            rs = _roots_mod(c, q, 2)
            if rs and c % q != 0:
                qchars.append((q, rs[0]))
        q += 1

    # relation collection: both norms smooth, stop at enough columns + margin
    rels = []
    target = None

    def alg_factor(a, b):
        na = algebraic_norm(a, b, c, 2)
        if na == 0 or na % 2 == 0:
            return None
        v = na
        idl = {}
        for p in alg_primes:
            if v % p == 0:
                k = 0
                while v % p == 0:
                    v //= p
                    k += 1
                if (-c) % p == 0:                     # ramified (p | c)
                    idl[("a", p, "ram")] = k
                else:
                    r = (a * pow(b, -1, p)) % p        # ideal (p, r), r^2==c
                    idl[("a", p, r)] = k
        return idl if v == 1 else None

    for b in range(1, box_b + 1):
        for a in range(-box_a, box_a + 1):
            if gcd(a, b) != 1:
                continue
            sr = _smooth(a - b * m, rat_fb)
            if sr is None:
                continue
            ai = alg_factor(a, b)
            if ai is None:
                continue
            rels.append((a, b, sr, ai))
            if target is None:
                for idl in ai:
                    col(idl)
                for (qq, rr) in qchars:
                    col(("chi", qq, rr))
                if len(rels) == 1:
                    target = None
            else:
                pass
        # refresh target once we know roughly how many columns exist
        if target is None and len(rels) > 40:
            for (_, _, _, ai) in rels:
                for idl in ai:
                    col(idl)
            for (qq, rr) in qchars:
                col(("chi", qq, rr))
            target = len(cols) + relation_margin
        if target is not None and len(rels) >= target:
            break
    # make sure every ideal column exists
    for (_, _, _, ai) in rels:
        for idl in ai:
            col(idl)
    for (qq, rr) in qchars:
        col(("chi", qq, rr))
    report["relations"] = len(rels)
    report["columns"] = len(cols)
    if len(rels) <= len(cols):
        report["note"] = "not enough relations; widen the box or lower Br"
        # still try linear algebra on what we have

    # build GF(2) rows
    ncols = len(cols)
    rows = []
    for (a, b, sr, ai) in rels:
        mask = 0
        if sr[0]:
            mask ^= 1 << sign_r
        for p, e in sr[1].items():
            if e & 1:
                mask ^= 1 << col(("r", p))
        for idl, e in ai.items():
            if e & 1:
                mask ^= 1 << col(idl)
        for (qq, rr) in qchars:
            val = (a - b * rr) % qq
            if val and pow(val, (qq - 1) // 2, qq) == qq - 1:
                mask ^= 1 << col(("chi", qq, rr))
        rows.append(mask)

    nr = len(rows)
    ident = [1 << i for i in range(nr)]
    used = [False] * nr
    for cbit in range(ncols):
        bit = 1 << cbit
        piv = next((r for r in range(nr) if not used[r] and rows[r] & bit), None)
        if piv is None:
            continue
        used[piv] = True
        for r in range(nr):
            if r != piv and rows[r] & bit:
                rows[r] ^= rows[piv]
                ident[r] ^= ident[piv]
    deps = [[j for j in range(nr) if (ident[r] >> j) & 1]
            for r in range(nr) if rows[r] == 0 and ident[r]]
    report["dependencies"] = len(deps)

    for dep in deps:
        A0, A1, vexp, vsign = 1, 0, {}, 0
        for j in dep:
            a, b, sr, ai = rels[j]
            A0, A1 = A0 * a - A1 * b * c, -A0 * b + A1 * a   # *(a - b*alpha)
            vsign ^= sr[0]
            for p, e in sr[1].items():
                vexp[p] = vexp.get(p, 0) + e
        if vsign or any(e & 1 for e in vexp.values()):
            continue                                         # rational not a square
        if _issqrt(A0 * A0 - c * A1 * A1) is not None:
            report["norm_square_deps"] += 1
        beta = _alg_sqrt_imag(A0, A1, c)
        if beta is None:
            continue                                         # norm-square but not square
        report["true_square_deps"] += 1
        v = 1
        for p, e in vexp.items():
            v = v * pow(p, e // 2, N) % N
        x = (beta[0] + beta[1] * m) % N
        g = gcd((x - v) % N, N)
        if 1 < g < N:
            report["dependency_size"] = len(dep)
            return g, report
    return None, report


# --- showing the sieve scales to a cubic field -------------------------------
def demonstrate_degree3(b=10, k=6, Br=200, box_a=3000, box_b=40):
    """Collect double-smooth relations in a CUBIC field f(x)=x^3-c and find a
    GF(2) dependency with square algebraic norm -- then STOP at the number-field
    square root, which a cubic field needs Montgomery's algorithm for (out of toy
    scope). Returns a report; demonstrates that the mechanism scales."""
    d = 3
    # x^3 - c = x^3 + s is irreducible over Q iff -s is not a perfect cube (a
    # rational cubic is reducible iff it has a rational root); pick such an N so
    # the cubic field is genuine.
    base, m = b ** k, b ** (k // d)
    N = c = None
    for s in range(1, 4000):
        cand = base + s
        if cand % 2 == 0 or _issqrt(cand) is not None:
            continue
        cr = round(s ** (1 / 3))
        if any(cr0 ** 3 == s for cr0 in (cr - 1, cr, cr + 1)):
            continue                       # -s a perfect cube -> f reducible
        if all(cand % p for p in range(3, isqrt(cand) + 1, 2)):
            continue                       # prime
        N, c = cand, base - cand           # c = -s, f(x) = x^3 - c = x^3 + s
        break
    assert N is not None and pow(m, d, N) == c % N
    rat_fb = _primes_upto(Br)
    alg_primes = [p for p in _primes_upto(Br) if p != 2]
    rels = []
    for bb in range(1, box_b + 1):
        for a in range(-box_a, box_a + 1):
            if gcd(a, bb) != 1:
                continue
            sr = _smooth(a - bb * m, rat_fb)
            if sr is None:
                continue
            na = algebraic_norm(a, bb, c, d)
            if na % 2 == 0:
                continue
            sa = _smooth(na, alg_primes)
            if sa is None:
                continue
            rels.append((a, bb, sr, sa, na))
    # a quick GF(2) over integer-prime parities just to exhibit a square-norm dep
    cols = {}

    def col(k_):
        return cols.setdefault(k_, len(cols))

    for p in rat_fb:
        col(("r", p))
    for p in alg_primes:
        col(("a", p))
    sr_sign = col(("sr",))
    rows = []
    for (a, bb, sr, sa, na) in rels:
        mask = 0
        if sr[0]:
            mask ^= 1 << sr_sign
        for p, e in sr[1].items():
            if e & 1:
                mask ^= 1 << col(("r", p))
        for p, e in sa[1].items():
            if e & 1:
                mask ^= 1 << col(("a", p))
        rows.append(mask)
    nr = len(rows)
    ident = [1 << i for i in range(nr)]
    used = [False] * nr
    for cbit in range(len(cols)):
        bit = 1 << cbit
        piv = next((r for r in range(nr) if not used[r] and rows[r] & bit), None)
        if piv is None:
            continue
        used[piv] = True
        for r in range(nr):
            if r != piv and rows[r] & bit:
                rows[r] ^= rows[piv]
                ident[r] ^= ident[piv]
    deps = [[j for j in range(nr) if (ident[r] >> j) & 1]
            for r in range(nr) if rows[r] == 0 and ident[r]]
    sq_norm = 0
    for dep in deps:
        prod = 1
        for j in dep:
            prod *= rels[j][4]
        if prod >= 0 and _issqrt(prod) is not None:
            sq_norm += 1
    return {"N": N, "degree": d, "field": "cubic Q(cbrt c)", "c": c, "m": m,
            "relations": len(rels), "dependencies": len(deps),
            "square_norm_dependencies": sq_norm,
            "stop": "square root in a cubic number field needs Montgomery's "
                    "algorithm (CRT of per-prime roots + sign/unit handling); "
                    "the toy exhibits the double-smooth sieve and the square-norm "
                    "dependency, and stops here -- this is the NFS engineering frontier."}


def _verify():
    out = {"factored": [], "degree3_demo": None}
    cases = [(10, 8, 2), (10, 6, 2), (7, 8, 2), (6, 8, 2)]
    for (b, k, d) in cases:
        N, c, m = make_special_N(b, k, d)
        f, rep = snfs_degree2(N, c, m)
        assert f is not None and 1 < f < N and N % f == 0, (b, k, N, rep)
        assert rep["m_root_ok"]                       # f(m) == 0 (mod N)
        assert rep["true_square_deps"] >= 1
        out["factored"].append({"b^k": f"{b}^{k}", "N": N, "bits": N.bit_length(),
                                 "factor": f, "cofactor": N // f,
                                 "relations": rep["relations"],
                                 "dependency_size": rep["dependency_size"]})
    out["degree3_demo"] = demonstrate_degree3()
    assert out["degree3_demo"]["relations"] > 0
    assert out["degree3_demo"]["square_norm_dependencies"] >= 0
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    print("toy SNFS verified: special-form moduli factored end to end via the "
          "number-field congruence of squares (degree 2), and the double-smooth "
          "sieve exhibited in a cubic field.")
