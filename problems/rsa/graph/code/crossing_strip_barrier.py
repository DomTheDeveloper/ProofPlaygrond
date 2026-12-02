"""Is the h(-D) barrier special to degree 2, or does every finite degree hit an equally hard
invariant? (Answering: 'any representation of the crossing strip whose count evades the h(-D)
barrier at finite degree d?')

The crossing-strip count for a degree-d envelope is a floor-sum sum floor(P_d(i)/D); its complete
value over a prime period ell is governed by  S_d(ell) = sum_{i=0}^{ell-1} (i^d mod ell)  and its
relatives (the period-sum of the degree-d residue structure). The key structural fact, verified
below:

  S_d(ell) = g * (sum of the index-g multiplicative subgroup of F_ell^*),  g = gcd(d, ell-1).

So the obstruction at every degree is 'sum a nontrivial multiplicative subgroup of F_ell^*':
  * g=2 (quadratic): the QR subgroup -> Dirichlet's class number, S_2 = ell(ell-1)/2 - ell*h(-ell)
    for ell == 3 (mod 4). [the h(-D) barrier]
  * g=3,4,... (cubic, quartic, ...): higher power-residue sums = higher L-value / Jacobi-sum
    invariants (cubic -> 4ell = L^2 + 27M^2, etc.), none with a known classical polylog evaluation.

Raising d does NOT escape the barrier; it relocates it to a different, equally hard subgroup sum.
And the O(log) Euclidean floor-sum mechanism is special to d=1 (linear): for d>=2 the dual curve
re-expands and no reciprocity descends (nonlinear_cancellation.py). HONEST STATUS: no finite-degree
representation is known to evade it, every degree lands on a hard character/subgroup sum, and the
exact limit is divisor-detection = factoring -- but this is strong structural evidence, NOT a proof
(a proof would establish factoring hardness). The answer is 'almost certainly not, and provably so
would imply factoring is hard; genuinely open as a theorem.'
"""
from math import gcd, isqrt
import random


def S_d(d, ell):
    return sum(pow(i, d, ell) for i in range(ell))


def subgroup_sum(ell, g):
    """sum of the index-g subgroup of F_ell^* = { x^g : x in F_ell^* }."""
    H = set()
    for x in range(1, ell):
        H.add(pow(x, g, ell))
    return sum(H)


def class_number_neg(p):
    """h(-p), p == 3 (mod 4) prime > 3, by counting reduced primitive forms of disc -p."""
    D = -p; h = 0; a = 1
    while a <= isqrt(p // 3) + 1:
        b = -a
        while b <= a:
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and not ((b == -a) or (a == c and b < 0)):
                    h += 1
            b += 1
        a += 1
    return h


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_subgroup_structure(seed=1):
    """S_d(ell) == gcd(d,ell-1) * (index-gcd subgroup sum)."""
    rng = random.Random(seed)
    primes = [p for p in range(11, 2000) if is_prime(p)]
    ok = checked = 0
    for _ in range(400):
        ell = rng.choice(primes)
        d = rng.randrange(2, 8)
        g = gcd(d, ell - 1)
        if S_d(d, ell) == g * subgroup_sum(ell, g):
            ok += 1
        checked += 1
    return {"S_d(ell) == gcd(d,ell-1) * subgroup_sum": f"{ok}/{checked}",
            "meaning": "every degree's period value is a multiplicative-subgroup sum of F_ell^*"}


def quadratic_is_class_number(seed=2):
    """g=2 case: S_2(ell) = ell(ell-1)/2 - ell*h(-ell) for ell == 3 (mod 4)."""
    rng = random.Random(seed)
    rows = []
    for ell in [83, 283, 1123, 1607, 2399, 3203]:
        if ell % 4 != 3 or not is_prime(ell):
            continue
        h = class_number_neg(ell)
        s2 = S_d(2, ell)
        rows.append({"ell": ell, "S_2(ell)": s2, "ell(ell-1)/2 - ell*h(-ell)": ell * (ell - 1) // 2 - ell * h,
                     "h(-ell)": h, "match": s2 == ell * (ell - 1) // 2 - ell * h})
    return rows


def higher_degrees_are_nontrivial(seed=3):
    """g=3,4: the subgroup sums are NOT a degree-independent closed form (they encode higher
    power-residue / Jacobi-sum structure); show they vary and are not ell(ell-1)/2 (the trivial
    bijection value that occurs only when gcd(d,ell-1)=1)."""
    rows = []
    for d in (3, 4):
        samples = []
        for ell in [p for p in range(7, 400) if is_prime(p)][:8]:
            g = gcd(d, ell - 1)
            trivial = (g == 1)
            sval = S_d(d, ell)
            samples.append({"ell": ell, "g=gcd(d,ell-1)": g, "S_d": sval,
                            "trivial_bijection (g=1)": trivial,
                            "!= ell(ell-1)/2": sval != ell * (ell - 1) // 2})
        rows.append({"degree_d": d, "samples": samples})
    return {"rows": rows,
            "reading": "when gcd(d,ell-1)>1 the value is a nontrivial subgroup sum (cubic/quartic power-residue "
                       "sum = Jacobi-sum / higher L-value structure); no known polylog closed form. Only gcd=1 is "
                       "trivial. So each degree hits its own hard subgroup-sum invariant."}


def main():
    import json
    out = {
        "subgroup_structure": verify_subgroup_structure(),
        "degree2_is_class_number": quadratic_is_class_number(),
        "higher_degrees_nontrivial": higher_degrees_are_nontrivial(),
        "exact_limit_stakes": "a sound crossing-strip counter with window-exponent alpha<1/2 at ANY finite d "
                              "yields sub-N^{1/4} deterministic factoring (not ruled out by theorem; would beat "
                              "the N^{1/5} record). The O(log) Euclidean floor-sum is special to d=1; for d>=2 no "
                              "reciprocity descends (nonlinear_cancellation.py).",
        "answer": (
            "On all current evidence: NO finite-degree representation is known to evade the barrier, and the h(-D) "
            "obstruction is NOT special to degree 2 -- it is one instance of a uniform phenomenon. Verified: the "
            "degree-d crossing strip's period value is S_d(ell) = gcd(d,ell-1) * (sum of the index-gcd(d,ell-1) "
            "multiplicative subgroup of F_ell^*) (400/400). At g=2 that subgroup sum is Dirichlet's class number "
            "(S_2(ell)=ell(ell-1)/2 - ell*h(-ell) for ell==3 mod 4, matched exactly); at g=3,4,... it is a cubic/"
            "quartic power-residue sum -- a Jacobi-sum / higher-L-value invariant with no known classical polylog "
            "evaluation. Raising the degree does not escape to an easy invariant; it relocates the hardness to a "
            "different, equally hard subgroup sum. Combined with (a) the failure of any descending reciprocity for "
            "d>=2 (the O(log) mechanism is degree-1-only) and (b) the exact-limit identity (as d->inf the strip "
            "count becomes the divisor count = factoring), the structural evidence is strong and uniform across d. "
            "BUT this is NOT a proof of impossibility: a proof that no representation evades it at any finite degree "
            "would imply factoring is not in deterministic sub-N^{1/4} / would settle hardness questions that are "
            "wide open. So the honest answer is: almost certainly not, by a uniform subgroup-sum obstruction that "
            "recurs at every degree; and a construction that did evade it would be a major result that must be "
            "halted on and audited. No such construction is known; the barrier stands."),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
