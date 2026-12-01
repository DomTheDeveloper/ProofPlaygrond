"""Exact public features and factor-labelled measurements. Python 3.10+."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import json
from factor_portfolio import (STRONG_OPTIONS, factor_integer, validate_options,
                              verified_pair, weakness_scan)
from crossings import COSTS as CROSSING_COSTS, DEFAULT_MODULI, DEFAULT_TWO_SQUARE_STEPS, measure_crossings
from power_congruences import power_charts
from progression_fibers import search_progressions
from residues import candidate_sums, default_windows, local_charts, square_table, sum_residues
from eisenstein.observation import DEFAULT_BLOCK_LIMIT, measure as measure_minus3


@lru_cache(maxsize=12)
def primes_through(limit):
    if limit < 2:
        return ()
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = bytes((limit - start) // p + 1)
    return tuple(i for i, prime in enumerate(sieve) if prime)


@lru_cache(maxsize=64)
def prime_prefix(count):
    if count < 1:
        return ()
    limit = max(16, count * (count.bit_length() + 2))
    while True:
        primes = primes_through(limit)
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


MODULI = primes_through(199)[1:]


@lru_cache(maxsize=None)
def totient(m):
    n, result = m, m
    for r in range(2, isqrt(m) + 1):
        if n % r == 0:
            result -= result // r
            while n % r == 0:
                n //= r
    if n > 1:
        result -= result // n
    return result


def capped_power(a, exponent, cap):
    """min(a**exponent, cap), without constructing an uncapped large power."""
    if cap <= 1 or a >= cap and exponent > 0:
        return cap
    if exponent >= cap.bit_length():  # a >= 2
        return cap
    return min(pow(a, exponent), cap)


def tower_cap(a, height, cap):
    value = 1
    for _ in range(height):
        if value >= cap:
            break
        value = capped_power(a, value, cap)
    return min(value, cap)


@lru_cache(maxsize=None)
def stable_height(m):
    """A proved uniform height above which every base >= 2 stabilizes modulo m."""
    if m == 1:
        return 0
    f = totient(m)
    h, value = 0, 1
    while value < f:
        value = capped_power(2, value, f)
        h += 1
    return 1 + max(stable_height(f), h)


@lru_cache(maxsize=65000)
def _tower(a, height, m):
    if m == 1:
        return 0
    if height == 0:
        return 1 % m
    f = totient(m)
    small = tower_cap(a, height - 1, f)
    exponent = small if small < f else f + _tower(a, min(height - 1, stable_height(f)), f)
    return pow(a, exponent, m)


def tower_mod(a, height, m):
    return _tower(a, min(height, stable_height(m)), m)


def pent_cap(a, height, cap):
    value = 1
    for _ in range(height):
        if value >= cap:
            break
        value = tower_cap(a, value, cap)
    return min(value, cap)


def hyper_mod(rank, a, height, m):
    """Prime/digit conventions: a >= 2, height >= 0, positive known modulus."""
    if a < 2 or height < 0 or m < 1:
        raise ValueError("need base >= 2, nonnegative height, and positive modulus")
    if rank == 2:
        return (a * height) % m
    if rank == 3:
        return pow(a, height, m)
    if rank == 4:
        return tower_mod(a, height, m)
    if rank == 5:
        if height == 0:
            return 1 % m
        return tower_mod(a, pent_cap(a, height - 1, stable_height(m)), m)
    raise ValueError("supported ranks are 2 through 5")


def digits(n, base=10):
    if n < 0 or base < 2:
        raise ValueError("expected n >= 0 and base >= 2")
    if n == 0:
        return (0,)
    items = []
    while n:
        n, digit = divmod(n, base)
        items.append(digit)
    return tuple(reversed(items))


def digit_function(ds, rank, modulus=None, shift=0, reverse=False):
    seq = reversed(ds) if reverse else iter(ds)
    weights = prime_prefix(len(ds) + shift)[shift:]
    if modulus is None:
        if rank == 2:
            return sum(a * d for a, d in zip(weights, seq))
        if rank == 3:
            return sum(pow(a, d) for a, d in zip(weights, seq))
        raise ValueError("supply a modulus for tower and pentation sums")
    return sum(hyper_mod(rank, a, d, modulus) for a, d in zip(weights, seq)) % modulus


def common_divisor(n, ell):
    """Line marker SMALL_FACTOR. Only a proper divisor is a factor hit."""
    d = gcd(n, ell)
    return d if 1 < d < n else None


def coset_measure(n, ell, u, v):
    """Return image size s and z**s for hidden z=p**u * N**v modulo ell."""
    n0 = n % ell
    if n0 == 0:
        raise ValueError("unit chart excludes ell dividing N")
    s = (ell - 1) // gcd(ell - 1, u)
    return s, pow(n0, (s * v) % (ell - 1), ell)  # PUBLIC_POWER


def affine_candidates(n, ell, h, k):
    """All locally admissible h*(p+q)+k*N, using only N."""
    n0 = n % ell
    if n0 == 0:
        raise ValueError("unit chart excludes ell dividing N")
    if ell in MODULI:
        return {(h * s + k * n0) % ell for s in sum_residues(n0, ell)}  # PUBLIC_SUM_SET
    return {(h * (x + n0 * pow(x, -1, ell)) + k * n0) % ell
            for x in range(1, ell)}  # PUBLIC_SUM_SET


def affine_size(n, ell):
    n0 = n % ell
    if not n0:
        raise ValueError("unit chart excludes ell dividing N")
    roots = 2 if pow(n0, (ell-1)//2, ell) == 1 else 0
    return (ell - 1 + roots) // 2  # PUBLIC_SUM_SIZE


def affine_accepts(n, ell, h, k, target):
    if ell in MODULI:
        if h % ell == 0:
            raise ValueError("base is not invertible for the given modulus")
        r = n % ell
        z = (target - (k % ell) * r) % ell
        flags, _ = square_table(ell)
        return bool(flags[(z*z - 4*(h % ell)**2*r) % ell])  # PUBLIC_SUM_TEST
    s = ((target - k * n) * pow(h, -1, ell)) % ell
    delta = (s*s - 4*n) % ell
    return pow(delta, (ell-1)//2, ell) != ell-1  # PUBLIC_SUM_TEST


def singleton_sum_label(n, ell, k):
    if ell == 3 and n % 3 == 2:
        return k * n % 3  # PUBLIC_SINGLETON
    return None


def mixed_products(n):
    return (n, n*n, 2*n, n*n*n)  # PUBLIC_PRODUCTS


def public_quartic_moment(n, ell):
    if ell % 4 != 1 or pow(n, (ell-1)//2, ell) != ell-1:
        return None
    d = (ell - 1) // 4
    return 2 * pow(n, d, ell) % ell  # PUBLIC_QUARTIC


def labelled_monomial(p, q, ell, u, v):
    return pow(p, u, ell) * pow(p*q, v, ell) % ell  # LABELLED_POWER


def labelled_affine(p, q, ell, h, k):
    return (h * (p+q) + k * p*q) % ell  # LABELLED_SUM


def signatures(n, rank, modulus):
    ds = digits(n)
    return tuple(digit_function(ds, rank, modulus, shift, reverse)
                 for shift in (0, 1, 4) for reverse in (False, True))


def features(n):
    ds = digits(n)
    values = {"bit_length": n.bit_length(), "digit_count": len(ds), "digit_sum": sum(ds),
              "parity": n & 1, "digit_histogram": dict(sorted(Counter(ds).items())),
              "prime_times_digit": digit_function(ds, 2),
              "prime_power_digit": digit_function(ds, 3)}
    for m in (31, 97, 1009):
        values[f"mod_{m}"] = {f"H{r}": digit_function(ds, r, m) for r in (2, 3, 4, 5)}
    return values


def basic_profile(n):
    if n < 2:
        raise ValueError("expected N >= 2")
    small = [r for r in (2,) + MODULI if common_divisor(n, r)]
    unit = {}
    for ell in MODULI:
        if n % ell == 0:
            continue
        chi = pow(n, (ell-1)//2, ell)
        unit[str(ell)] = {"N_mod": n % ell, "legendre_product": 1 if chi == 1 else -1,
                          "possible_sum_residues": list(sum_residues(n, ell)),
                          "quartic_power_sum_squared": public_quartic_moment(n, ell)}
    # This test certifies compositeness on failure; passing supplies no primality proof.
    witness = pow(2, n - 1, n)
    return {"N": str(n), "features": features(n), "proper_small_divisors_through_199": small,
            "base_2_fermat_residue": str(witness), "composite_certificate": bool(small) or (n != 2 and witness != 1),
            "unit_charts": unit, "costs": {
                "digit_read": "O(b^2) repeated word-base division, O(b) bits",
                "prime_setup": "O(D log^3(2D)) bit operations and O(D log^2(2D)) bits conservatively",
                "parity":"O(1) on a resident binary integer", "digit_count_sum_histogram":"O(D log(2D)) after decoding",
                "rank2_rank3_decimal_exact":"O(D log^2(2D)) after decoding and prime setup",
                "rank2_5_mod_fixed":"O(D log^2(2D)) warm after decoding, with fixed rank and modulus",
                "small_divisors":"O(46*b*log^2(199))", "fermat":"O(b^3) schoolbook bit operations",
                "affine_sets":"O(sum_ell (b*t+ell*t^2)) schoolbook bit operations with a fixed chart, t=ceil(log2 ell); includes explicit lists",
                "factor_label":"conditional on N=pq, p>q prime. Public computations accept all integers N>=2."}}


def gap120(n):
    if n % 120 == 97:
        return (24, 96)  # PUBLIC_GAP_120
    return None


FILTER_MODULI = (31,29,23,19,17,13,11,7,5,3)
FILTER_SQUARES = {ell:{x*x%ell for x in range(ell)} for ell in FILTER_MODULI}


def bounded_sum_window(n, low, high, *, max_blocks=64, max_candidates=256):
    """Preserve the legacy local predicate, with both traversal and output caps."""
    if (type(low) is not int or type(high) is not int or not 0 <= low <= high):
        raise ValueError("sum_window requires integer endpoints 0 <= LOW <= HIGH")
    out = {"low": low, "high": high, "compatible_sums": [], "complete": False,
           "blocks": 0, "positions_screened": 0, "reason": None,
           "max_blocks": max_blocks, "max_candidates": max_candidates}
    if not max_blocks or not max_candidates:
        out["reason"] = "block_budget" if not max_blocks else "candidate_budget"
        return out
    index = default_windows()
    selected = index.prepare(n)
    first = low + ((1 - n % 2 - low) % 2)
    while first <= high:
        if out["blocks"] >= max_blocks:
            out["reason"] = "block_budget"
            return out
        count = min(index.width, 1 + (high - first) // 2)
        mask = index.block(selected, first, count)
        out["blocks"] += 1
        out["positions_screened"] += count
        while mask:
            if len(out["compatible_sums"]) >= max_candidates:
                out["reason"] = "candidate_budget"
                return out
            bit = mask & -mask
            out["compatible_sums"].append(first + 2*(bit.bit_length()-1))
            mask ^= bit
        first += 2*count
    out.update(complete=True, reason="interval_exhausted")
    return out


def solve(n, *, sieve_index_limit=100000, minus3_blocks=DEFAULT_BLOCK_LIMIT,
          minus3_multiplicity=None, crossing_moduli=DEFAULT_MODULI,
          lucas_probe=None, two_square_steps=DEFAULT_TWO_SQUARE_STEPS, sum_window=None,
          power_degrees=(1, 2), tooth_bounds=None, tooth_max_blocks=256, tooth_max_squares=16,
          tooth_trace=False, factor_search=True, factor_options=None, include_catalog=True,
          sum_strategy="segmented", split_sum_options=None, factor_strength=None):
    """Return the atlas observations and a separately verified factorization.

    The automatic progression interval is a search heuristic, never a claim
    about unknown factor sizes. Every successful stage must supply an exact
    proper split. Set factor_search=False for the diagnostic-only behavior.
    Explicit sum_window reporting is now bounded; inspect its complete flag.

    factor_strength selects the factoring effort:
      None     the default bounded portfolio (unchanged behaviour);
      "weak"   a fast screen for weaknesses a secure RSA key lacks (weakness_scan),
               reporting any factor it happens to recover;
      "strong" the maximum-effort bounded preset (STRONG_OPTIONS), still abstaining
               on a balanced RSA modulus rather than guessing.
    """
    from public_catalog import public_catalog
    from compile_order import compiled_order
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer N >= 2")
    if type(factor_search) is not bool or type(include_catalog) is not bool:
        raise ValueError("factor_search and include_catalog must be booleans")
    if factor_strength not in (None, "weak", "strong"):
        raise ValueError("factor_strength must be None, 'weak', or 'strong'")
    config = validate_options(factor_options)
    if sum_strategy not in ("segmented", "split_crt"):
        raise ValueError("sum_strategy must be segmented or split_crt")
    if sum_strategy == "split_crt" and sum_window is None:
        raise ValueError("split_crt requires an explicit inclusive sum_window")
    if split_sum_options is not None and sum_strategy != "split_crt":
        raise ValueError("split_sum_options requires sum_strategy='split_crt'")
    ans = basic_profile(n)
    ans["power_sum_congruences"] = power_charts(n, power_degrees)
    ans["costs"]["power_sum_congruences"] = {
        "model": "schoolbook bit operations per positive degree k, b=N.bit_length(), t=bit length of the returned modulus, d=number of divisors of 2k, h=bit length of 2k",
        "T_build": "0 for k=1,2; other degrees use a cached O(sqrt(k+1)*(1+d)*h^3) divisor and primality trial plan",
        "T_setup": "O(b) for the shared default reduction modulo 2880; O(d*(b*h+h^3)) for each general degree",
        "T_online": "O((d+1)*h*t^2+b*t) for assembling the modulus and modular powers, O(b) at fixed degree",
        "T_verify": "optional with labels: two modular powers in O(b*t+h*t^2) bits; the proof justifies the unlabelled return",
        "S_index": "O(d*h) bits per cached plan, up to 64 distinct degrees",
        "S_peak": "resident index and O(b+t+d*h) bits of arithmetic and output per degree",
    }
    if tooth_bounds is not None:
        lower, upper = tooth_bounds
        ans["tooth_search"] = search_progressions(n, lower, upper, max_blocks=tooth_max_blocks,
                                                  max_squares=tooth_max_squares, trace=tooth_trace)
        ans["costs"]["tooth_search"] = {
            "model": "fixed prime chart through 97, fixed 4096-bit masks and 256-lane limit, b=max bit length of N and factor bounds, h processed blocks, K survivors, z candidate square tests",
            "T_build": "constant in b for the fixed index; dense small CRT rows through 11 and sparse square tables through 97; see paper for variable-chart costs",
            "T_setup": "O((1+h)*b^2 + K*(b^2+b*log(K+2))) bit operations, including public bounds, layout, filtering and sorting survivors",
            "T_online": "O((1+b+z)*b^2*log(b+2) + (b+z)*b*log(K+2)) for bisection, rank queries and full square tests at fixed chart, including block skips in the at-most-two-block layout",
            "T_verify": "O(b^2) for final exact division, order, bounds and product under the distinct-prime promise",
            "S_index": "constant in b for this fixed reusable chart; retained bytes are measured in progression-benchmark.json",
            "S_peak": "index plus O((1+K)*b) bits for the progressions layout, and optional O(b^2) bits for the trace",
        }
    ans["sum_gap_residues"] = local_charts(n)
    ans["costs"]["sum_gap_residues"] = {
        "model": "word RAM for the seven primes <=19; b is the input bit length; w is word width",
        "T_build": "O(sum ell) for square flags, plus up to O(sum ell^2) to generate all cached rows",
        "T_setup": "O(7*ceil(b/w)) small-modulus reductions per N",
        "T_online": "O(sum ell) to materialize the three sorted output lists",
        "T_verify": "optional O(sum ell^2) independent local pair enumeration",
        "S_index": "13 bytes for the packed square flags; up to O(sum ell^2) words with decoded rows cached",
        "S_peak": "index, input and O(sum ell) output words",
    }
    if sum_window is not None:
        low, high = sum_window
        ans["sum_window"] = bounded_sum_window(n, low, high, max_blocks=config["sum_blocks"],
                                                max_candidates=config["sum_candidates"])
        ans["costs"]["sum_window"] = {
            "model": "seven fixed primes; W=256, J parity positions, K survivors, D=ceil((W+38)/w), a=max bit length of interval endpoints and N",
            "T_build": "O(sum ell^2 + D*sum ell) word operations for the fixed primes",
            "T_setup": "O(7*ceil(b/w)) to select the seven index rows, once per N",
            "T_online": "O((1+ceil(J/W))*7*(D+ceil(a/w))+K*(D+ceil(a/w))) word operations",
            "T_verify": "local list: scalar replay O(7*J*ceil(a/w)); optional integer square and product check O(a^2) bits per candidate",
            "S_index": "O(D*sum ell) words of periodic masks plus O(sum ell) square data",
            "S_peak": "index, O(D+ceil(a/w)) workspace words and O(K*ceil(a/w)) output words",
        }
        if factor_search:
            if sum_strategy == "split_crt":
                from split_sum import search_split_sum
                split_options = {"max_candidates": config["sum_candidates"]}
                if split_sum_options is not None:
                    split_options.update(split_sum_options)
                ans["sum_search"] = search_split_sum(n, low, high, **split_options)
            else:
                from missing_sum import search_missing_sum
                ans["sum_search"] = search_missing_sum(n, sum_bounds=(low, high),
                    max_blocks=config["sum_blocks"], max_candidates=config["sum_candidates"])
    observation = measure_minus3(n, ans["proper_small_divisors_through_199"],
                                 max_blocks=minus3_blocks, multiplicity=minus3_multiplicity)
    ans["minus3"] = observation
    crossings = measure_crossings(n, ans["proper_small_divisors_through_199"], minus3=observation,
                                  moduli=crossing_moduli, lucas_probe=lucas_probe,
                                  two_square_steps=two_square_steps, trial_bound=MODULI[-1])
    ans["crossings"] = crossings
    ans["costs"]["crossings"] = dict(CROSSING_COSTS)
    chart = ans["unit_charts"].get("3")
    if chart is not None and observation["status"] != "outside_domain":
        label = observation["under_semiprime_promise"]
        chart["possible_sum_residues_under_semiprime_promise"] = (
            [label["sum_mod_3"]] if label is not None else list(chart["possible_sum_residues"])
        )
    ans["costs"]["minus3"] = {
        "model": "bit operations; b=bit_length(N), k=visited top-level blocks, w=returned norm points",
        "T_build": "0", "T_setup": "poly(b) for tangent lines; poly(b,m) for lattice parameters",
        "T_online": "tangent lines O((1+k)*poly(b)); full scan O(N^(1/3)*poly(b)); "
                    "lattice full scan O_m(N^((m+1)/(4m+2))*poly(b)) for fixed multiplicity m; "
                    "32 optional cube-witness bases cost O(b^3) with schoolbook arithmetic",
        "T_verify": "O(b^2) per positive witness or proper divisor; rerun the complete scan for an empty sector",
        "S_index": "0", "S_peak": "poly(b)+O(w*b) bits for tangent lines; poly(b,m)+O(w*b) bits for the lattice",
    }
    ans["gap_mod_120_under_semiprime_promise"] = gap120(n)
    ans["costs"]["gap120"] = "O(b) at fixed modulus 120"
    ans["F_filter_order"] = compiled_order(n)
    ans["costs"]["F_filter_order"] = "O(K*(b*t+t^2)+K*log(2K)*t) including ties, using public square tables; this order evaluates a necessary predicate on a proposed sum"
    ans["sieve_index_limit"] = sieve_index_limit
    if include_catalog:
        ans["A_catalog"] = public_catalog(n, sieve_index_limit, minus3=observation, crossings=crossings)
    ans["catalog_included"] = include_catalog
    ans["factor_strength"] = factor_strength
    if factor_search and factor_strength == "weak":
        # Weak indicator: a fast red-flag screen; report any factor it recovers.
        scan = weakness_scan(n)
        ans["weakness_scan"] = scan
        ans["costs"]["weakness_scan"] = {
            "model": "b=bit_length(N); bounded checks, each reported factor divides N exactly",
            "note": "a securely generated RSA modulus fires no check; this is not a full factorization",
        }
        recovered = next((f["factor"] for f in scan["findings"] if "factor" in f), None)
        pair = verified_pair(n, recovered) if recovered else None
        ans["factorization"] = {"status": "factored" if pair else "weak_scan",
                                "factors": pair, "method": "weakness_scan" if pair else None,
                                "verified": bool(pair), "appears_weak": scan["appears_weak"]}
        ans["status"] = ans["factorization"]["status"]
        ans["factors"] = pair
    elif factor_search:
        known = [("minus3", observation["factor_pair"]),
                 ("tooth_search", ans.get("tooth_search", {}).get("pair")),
                 ("sum_search", ans.get("sum_search", {}).get("factors"))]
        portfolio_options = dict(config)
        if factor_strength == "strong":
            portfolio_options.update(STRONG_OPTIONS)
        # A supplied sum interval has already consumed its global sum budget.
        if sum_window is not None:
            portfolio_options["sum_blocks"] = 0
        ans["factorization"] = factor_integer(n, options=portfolio_options,
            known_divisors=ans["proper_small_divisors_through_199"], known_pairs=known,
            sum_bounds=sum_window, factor_bounds=tooth_bounds, progression_done=tooth_bounds is not None)
        ans["factorization"]["requested_options"] = portfolio_options
        ans["costs"]["factorization"] = ans["factorization"]["costs"]
        ans["status"] = ans["factorization"]["status"]
        ans["factors"] = ans["factorization"]["factors"]
    else:
        ans["status"], ans["factors"] = "not_run", None
    return ans


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    work = parser.add_mutually_exclusive_group()
    work.add_argument("--minus3-blocks", type=int, default=DEFAULT_BLOCK_LIMIT,
                      help="maximum number of top-level norm blocks (default: %(default)s)")
    work.add_argument("--minus3-all", dest="minus3_blocks", action="store_const", const=None,
                      help="cover the entire norm sector")
    parser.add_argument("--minus3-multiplicity", type=int,
                        help="use the paper's SymPy lattice search at this positive multiplicity")
    parser.add_argument("--crossing-modulus", dest="crossing_moduli", action="append", type=int,
                        help="positive modulus for the residue profile (repeat to choose several)")
    parser.add_argument("--lucas", nargs=3, type=int, metavar=("P", "Q", "K"),
                        help="return U_K(P,Q) and V_K(P,Q) modulo N")
    squares = parser.add_mutually_exclusive_group()
    squares.add_argument("--two-square-steps", type=int, default=DEFAULT_TWO_SQUARE_STEPS,
                         help="maximum square coordinates to test (default: %(default)s)")
    squares.add_argument("--two-square-all", dest="two_square_steps", action="store_const", const=None,
                         help="allow the entire two-square search, up to 1+floor(sqrt(N/2)) coordinates")
    parser.add_argument("--sum-window", nargs=2, type=int, metavar=("LOW", "HIGH"),
                        help="list locally compatible factor sums in this inclusive interval")
    parser.add_argument("--power-degree", dest="power_degrees", action="append", type=int,
                        help="positive power-sum degree (repeatable, default 1 and 2)")
    parser.add_argument("--tooth-bounds", nargs=2, type=int, metavar=("LOW", "HIGH"),
                        help="search under the promise LOW <= q < p <= HIGH")
    parser.add_argument("--tooth-max-blocks", type=int, default=256,
                        help="maximum number of 4096-position blocks per tooth search")
    parser.add_argument("--tooth-max-squares", type=int, default=16,
                        help="global number of candidate integer-square tests allowed")
    parser.add_argument("--tooth-trace", action="store_true", help="return all visited numeric midpoints")
    parser.add_argument("--sieve-index-limit", type=int, default=100000,
                        help="bound the existing optional prime index")
    parser.add_argument("--no-factor-search", action="store_true",
                        help="compute the original diagnostic profile without the factor portfolio")
    parser.add_argument("--no-catalog", action="store_true",
                        help="omit the large expression catalogue; retain factor searches and observations")
    parser.add_argument("--sum-strategy", choices=("segmented", "split_crt"), default="segmented",
                        help="split_crt requires --sum-window; both strategies have explicit work caps")
    strength = parser.add_mutually_exclusive_group()
    strength.add_argument("--weak", action="store_const", dest="factor_strength", const="weak",
                          help="weak indicator: fast scan for weaknesses a secure RSA key lacks")
    strength.add_argument("--strong", action="store_const", dest="factor_strength", const="strong",
                          help="strong indicator: maximum-effort bounded factoring preset")
    parser.set_defaults(factor_strength=None)
    for name, default in validate_options().items():
        parser.add_argument("--factor-" + name.replace("_", "-"), type=int, default=default,
                            help="factor portfolio budget (default: %(default)s)")
    args = parser.parse_args()
    if args.power_degrees and min(args.power_degrees) < 1:
        parser.error("--power-degree must be positive")
    if args.tooth_bounds and not 2 <= args.tooth_bounds[0] < args.tooth_bounds[1]:
        parser.error("--tooth-bounds must satisfy 2 <= LOW < HIGH")
    if min(args.tooth_max_blocks, args.tooth_max_squares) < 0:
        parser.error("tooth search budgets must be nonnegative")
    if args.sum_window is not None and args.sum_window[0] > args.sum_window[1]:
        parser.error("the sum window must satisfy LOW <= HIGH")
    if args.minus3_blocks is not None and args.minus3_blocks < 0:
        parser.error("--minus3-blocks must be nonnegative")
    if args.minus3_multiplicity is not None and args.minus3_multiplicity < 1:
        parser.error("--minus3-multiplicity must be positive")
    if args.crossing_moduli and min(args.crossing_moduli) < 1:
        parser.error("--crossing-modulus must be positive")
    if args.lucas and args.lucas[2] < 0:
        parser.error("the Lucas index must be nonnegative")
    if args.two_square_steps is not None and args.two_square_steps < 0:
        parser.error("--two-square-steps must be nonnegative")
    factor_options = {name: getattr(args, "factor_" + name) for name in validate_options()}
    if min(factor_options.values()) < 0:
        parser.error("factor portfolio budgets must be nonnegative")
    if args.sum_strategy == "split_crt" and args.sum_window is None:
        parser.error("--sum-strategy split_crt requires --sum-window")
    print(json.dumps(solve(args.N, minus3_blocks=args.minus3_blocks,
                           minus3_multiplicity=args.minus3_multiplicity,
                           crossing_moduli=args.crossing_moduli or DEFAULT_MODULI,
                           lucas_probe=args.lucas, two_square_steps=args.two_square_steps,
                           sieve_index_limit=args.sieve_index_limit, sum_window=args.sum_window,
                           power_degrees=args.power_degrees or (1, 2), tooth_bounds=args.tooth_bounds,
                           tooth_max_blocks=args.tooth_max_blocks, tooth_max_squares=args.tooth_max_squares,
                           tooth_trace=args.tooth_trace, factor_search=not args.no_factor_search,
                           factor_options=factor_options, include_catalog=not args.no_catalog,
                           sum_strategy=args.sum_strategy, factor_strength=args.factor_strength), indent=2))
