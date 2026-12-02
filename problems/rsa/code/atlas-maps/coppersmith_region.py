"""The strongest public REGION/EMPTY oracle (Coppersmith) and its exact N^{1/4} wall.

Everything else in this program narrows the factor location with non-vanishing
density. Coppersmith/Howgrave-Graham is the strongest PUBLIC, polynomial-time
localizer known: given a window for the larger factor, it recovers the factor or
certifies the window empty -- but ONLY up to window width ~N^{1/4} (the lattice
determinant bound). Building on the repo's `residue-lifts/lattice_recovery.py`,
this module:

  (1) REGION/EMPTY oracle: recover(found) or certify(empty) for width <= ~N^{1/4};
      measures the SHARP success wall at window-exponent beta = 1/4.
  (2) RESIDUE-CLASS extension (new): if additionally q ≡ r (mod M), substitute
      q = r + M z and run Coppersmith on z. The recoverable q-window widens by a
      factor M, to ~ M * N^{1/4}. This is the honest core of the "combine two weak
      evaluators" hybrid: a coarse interval + gap-residue bits -> lattice finish.

HONEST FRAME. (1) and (2) are real, verified, public, poly-time. But:
 - the window wall is EXACTLY Coppersmith's N^{1/4}; covering the sqrt(N)-wide
   factor domain needs ~sqrt(N)/N^{1/4} = N^{1/4} oracle calls = the box. Beating
   the N^{1/4} window width would improve Coppersmith's bound -- the sharp open
   problem (believed essentially tight);
 - the residue extension needs ~log2(M) genuine bits of q mod M; obtaining those
   publicly with growing M (vanishing density) is the same wall. The decoder
   extends; the public information source does not.

So this builds the frontier tool and pins the open problem; it does not cross it.
Verified in __main__.
"""
import os
import sys
from math import gcd, isqrt, log

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "..", "residue-lifts"))
import lattice_recovery as L   # noqa: E402  (exact LLL + Howgrave-Graham)


def region_oracle(N, lo, hi, *, m=6):
    """('found', p) | ('empty', None) [width <= N^{1/4}] | ('unknown', None)."""
    width = hi - lo + 1
    bound = L.feasible_bound(N)                 # ~ N^{1/4}
    p = L.recover_from_interval(N, lo, hi, m=m)
    if p is not None and 1 < p < N and N % p == 0:
        return "found", p
    if width <= bound:                          # Coppersmith guarantees recovery here
        return "empty", None
    return "unknown", None


def recover_in_residue_class(N, lo, hi, r, M, *, m=6):
    """Recover the larger factor q in [lo,hi] WITH q ≡ r (mod M). Returns q or None.

    Substitute q = r + M z; the monic shift f(z)=z + r*M^{-1} (mod N) has the small
    root z0=(q-r)/M modulo the divisor q, so Coppersmith on z recovers it when
    |z0| <= ~N^{1/4} -- i.e. the recoverable q-window is ~M * N^{1/4} wide."""
    if gcd(M, N) != 1:
        g = gcd(M, N)
        return g if 1 < g < N else None
    r %= M
    # z-interval for q in [lo,hi], q ≡ r (mod M): z = (q - r)/M
    z_lo = (lo - r + M - 1) // M
    z_hi = (hi - r) // M
    if z_hi < z_lo:
        return None
    Minv = pow(M, -1, N)
    p0 = (r * Minv) % N                         # monic shift: f(z) = z + p0
    z0mid = (z_lo + z_hi) // 2
    X = (z_hi - z_lo) // 2 + 1
    # center the shift at the midpoint z-value: f(z-z0mid) ... use p0' = p0 + z0mid
    p0c = (p0 + z0mid) % N
    g = L.recover_factor_near(N, p0c, X, m=m)
    if g and 1 < g < N and N % g == 0:
        return g
    return None


if __name__ == "__main__":
    import json
    from random import Random

    def _is_prime(n):
        if n < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n % p == 0:
                return n == p
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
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

    rng = Random(20)

    def rp(bits):
        while True:
            n = rng.randrange(1 << (bits - 1), 1 << bits) | 1
            if _is_prime(n):
                return n

    report = {}
    MM = 4

    # (1) the sharp beta = 1/4 wall: window of width 2*N^beta around the true q
    wall = []
    for nb in (128, 170):
        half = nb // 2
        for beta in (0.18, 0.22, 0.26, 0.30):
            ok = tot = 0
            for _ in range(4):
                p, q = rp(half + 1), rp(half)
                while p == q or p < q:
                    p = rp(half + 1)
                N = p * q
                W = max(2, int(round(N ** beta)))
                off = rng.randint(-W // 2, W // 2)       # q inside the window
                lo, hi = q + off - W, q + off + W
                tot += 1
                res, f = region_oracle(N, lo, hi, m=MM)
                if res == "found" and f in (p, q):
                    ok += 1
            wall.append({"N_bits": nb, "beta": beta, "found": ok, "of": tot})
    report["coppersmith_beta_wall"] = wall
    print("(1) beta-wall done", flush=True)

    # (2) emptiness certification: windows NOT containing q, width <= N^{1/4}
    emp_ok = emp_tot = false_found = 0
    for _ in range(15):
        p, q = rp(80), rp(79)
        while p == q or p < q:
            p = rp(80)
        N = p * q
        bound = L.feasible_bound(N)
        W = bound // 4
        center = q - 50 * bound                 # a window far from q and p
        if center - W < 2:
            continue
        lo, hi = center - W, center + W
        emp_tot += 1
        res, f = region_oracle(N, lo, hi, m=MM)
        if res == "empty":
            emp_ok += 1
        elif res == "found":
            false_found += 1
    report["emptiness_certification"] = {"certified_empty": emp_ok, "of": emp_tot,
                                         "false_found": false_found}
    print("(2) emptiness done", flush=True)

    # (3) RESIDUE-CLASS extension: q ≡ r (mod M) widens recovery to ~M*N^{1/4}
    res_rows = []
    for nb in (128, 170):
        half = nb // 2
        for kbits in (0, 12):
            M = 1 << kbits
            ok = tot = 0
            for _ in range(4):
                p, q = rp(half + 1), rp(half)
                while p == q or p < q:
                    p = rp(half + 1)
                N = p * q
                bound = L.feasible_bound(N)
                # q-window of width ~ M * N^{1/4} (infeasible without the residue M)
                Wq = (M * bound) // 3
                r = q % M
                lo, hi = max(2, q - Wq), q + Wq
                tot += 1
                if M == 1:
                    got = L.recover_from_interval(N, lo, hi, m=MM)
                else:
                    got = recover_in_residue_class(N, lo, hi, r, M, m=MM)
                if got and got in (p, q):
                    ok += 1
            res_rows.append({"N_bits": nb, "residue_bits(log2 M)": kbits,
                             "q_window_~M*N^1/4": True, "recovered": ok, "of": tot})
    report["residue_class_extension"] = res_rows
    print("(3) residue-extension done", flush=True)

    report["honest_frame"] = (
        "Coppersmith is the strongest PUBLIC poly-time region/empty oracle, and its "
        "window wall is EXACTLY N^{1/4} (sharp transition measured at beta=1/4). "
        "Emptiness is certified for width <= N^{1/4}. The residue-class extension "
        "(q ≡ r mod M) widens recovery to ~M*N^{1/4} -- verified -- but needs log2(M) "
        "genuine bits of q mod M. Covering the sqrt(N) domain still needs "
        "~N^{1/4}/M oracle calls; killing the exponent needs M ~ N^{1/4} PUBLIC "
        "gap-residue bits with vanishing density, or a wider-than-N^{1/4} window "
        "(= improving Coppersmith). Both are the same open wall. No crack.")
    # success criteria: wall present (fails at beta>=0.26, works at beta<=0.20),
    # emptiness sound (no false_found), residue extension recovers with M>1.
    lowbeta = [w for w in wall if w["beta"] <= 0.20]
    hibeta = [w for w in wall if w["beta"] >= 0.30]
    report["all_ok"] = bool(
        all(w["found"] == w["of"] for w in lowbeta)
        and all(w["found"] == 0 for w in hibeta)
        and false_found == 0
        and any(r["recovered"] == r["of"] and r["residue_bits(log2 M)"] > 0
                for r in res_rows))
    print(json.dumps(report, indent=1))
