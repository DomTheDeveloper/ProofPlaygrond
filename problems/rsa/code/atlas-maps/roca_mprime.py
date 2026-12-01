"""ROCA M' order-reduction (the Howgrave-Graham optimization) + honest reach.

Real RSALib uses a FIXED M = primorial(first n primes); its subgroup order
ord(65537 mod M) is astronomically large, so you cannot brute the exponent over
all of M. The attack instead picks a DIVISOR M' | M that maximizes M' while
keeping ord(65537 mod M') small enough to brute -- then p mod M' = 65537^{a'}
(mod M') for a' in [0, ord(M')), and a known-residue Coppersmith recovers p once
M' > N^(1/4).

`optimize_Mprime` implements that selection: greedily keep the primes of the base
that buy the most bits per unit of order (lcm) cost, until either the brute cap is
reached or M' clears N^(1/4). This is the exact mechanism of the CVE-2017-15361
attack; here it is demonstrated at the scale pure Python can actually run.

Honest wall: reaching 512/1024-bit *recovery* is a COMPUTE wall, not a mechanism
gap. The real attack needs brute ranges of ~2^20-2^30 against a fast (C/Sage)
optimized-lattice Coppersmith and spent CPU-weeks per key. This module builds the
correct M', shows how far |M'| (hence the recoverable N) scales with the brute
budget, and recovers a key well past the naive-M size -- then stops at the honest
pure-Python ceiling. It factors no real RSA.
"""
import sys
from math import lcm, isqrt

HERE = "/home/user/math/problems/rsa/code/atlas-maps"
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from strategies import is_probable_prime
from roca import GEN, gen_roca_key, roca_detect, factor_roca, _order


def order_capped(p, cap):
    """ord(65537 mod p), or None if it exceeds `cap` (so huge-order primes are
    rejected cheaply without computing the full order)."""
    o, x = 1, GEN % p
    while x != 1:
        x = x * GEN % p
        o += 1
        if o > cap:
            return None
    return o


def candidate_primes(n_primes, per_prime_cap):
    """The first `n_primes` odd primes (the real base is a primorial), paired with
    their 65537-order, keeping only those with order <= per_prime_cap."""
    out, c, seen = [], 3, 0
    while seen < n_primes:
        if is_probable_prime(c) and GEN % c != 0:
            seen += 1
            o = order_capped(c, per_prime_cap)
            if o is not None:
                out.append((c, o))
        c += 2
    return out


def optimize_Mprime(cands, brute_cap):
    """Greedy Howgrave-Graham selection: from (prime, order) candidates, keep a
    subset maximizing the product M' subject to lcm(orders) <= brute_cap. Primes
    are taken in decreasing bits-per-order-cost order. Returns (M', order, kept)."""
    import math
    scored = sorted(cands, key=lambda t: math.log(t[0]) / max(1, t[1]), reverse=True)
    M, order, kept = 1, 1, []
    for p, o in scored:
        no = lcm(order, o)
        if no <= brute_cap:
            M *= p
            order = no
            kept.append(p)
    return M, order, kept


def reach_table(n_primes=400, per_prime_cap=4000):
    """For a range of brute caps, the largest M' (hence recoverable N ~ 4|M'|)."""
    cands = candidate_primes(n_primes, per_prime_cap)
    rows = []
    for cap in (12, 120, 1200, 12000, 120000):
        M, order, kept = optimize_Mprime(cands, cap)
        rows.append({"brute_cap": cap, "Mprime_bits": M.bit_length(),
                     "order": order, "primes_kept": len(kept),
                     "max_recoverable_N_bits": 4 * M.bit_length()})
    return rows


def _verify():
    from random import Random
    rng = Random(11)
    out = {}
    cands = candidate_primes(400, per_prime_cap=4000)
    out["reach"] = reach_table()

    # Recover a key WELL past the naive 128-bit demo, within a pure-Python budget:
    # brute_cap 120 -> M' ~ 85 bits, order ~ 100, so N=256 has X = sqrt(N)/M' ~ 2^43
    # << N^(1/4)=2^64 and m=4 suffices in ~order Coppersmith calls.
    target_Nbits = 200
    Mp, order, kept = optimize_Mprime(cands, 120)
    out["chosen"] = {"brute_cap": 120, "Mprime_bits": Mp.bit_length(),
                     "order": order, "primes_kept": len(kept)}
    assert Mp.bit_length() > target_Nbits // 4 + 4
    assert Mp.bit_length() < target_Nbits // 2        # M' < p, so k>=1 (non-degenerate)
    p, q = gen_roca_key(Mp, target_Nbits, rng)
    N = p * q
    assert roca_detect(N, Mp, order) is not None
    f, info = factor_roca(N, Mp, order, m=3, t=3)
    assert f is not None and 1 < f < N and N % f == 0, info
    out["recovered_Nbits"] = N.bit_length()
    out["recover_info"] = info
    return out


if __name__ == "__main__":
    import json
    res = _verify()
    print("M' reach (brute cap -> largest M', recoverable N):")
    for r in res["reach"]:
        print(f"  cap {r['brute_cap']:>6}: M'={r['Mprime_bits']:>4}b order={r['order']:>7} "
              f"primes={r['primes_kept']:>3} -> N up to ~{r['max_recoverable_N_bits']}b")
    print(f"chosen: {res['chosen']}")
    print(f"RECOVERED a {res['recovered_Nbits']}-bit ROCA key via the optimized M' "
          f"(a' in [0,{res['recover_info']['order']}))")
    print("M' order-reduction verified. Reaching 512/1024-bit recovery is a COMPUTE "
          "wall (fast optimized Coppersmith + CPU-weeks), not a mechanism gap.")
