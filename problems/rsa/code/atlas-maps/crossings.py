"""Public residue, character, recurrence and two-square observations for the atlas."""
from math import gcd, isqrt


DEFAULT_MODULI = (
    6, 10, 12, 14, 15, 21, 25, 27, 32, 35, 49, 55, 64, 77, 81, 91,
    100, 121, 125, 128, 143, 169, 221, 256, 289, 323, 361, 1000, 1024,
    2310, 30030,
)
CHARACTER_BASES = (-1, 2, 3, 5, 7, 11, 13, 17, 19, -3, -7, 6, 10)
DEFAULT_TWO_SQUARE_STEPS = 32


def kronecker(a, n):
    """Kronecker (a|n) for any integer a and positive integer n."""
    if n < 1:
        raise ValueError("Kronecker denominator must be positive")
    if n & 1:
        if a == -1:
            return 1 if (n & 3) == 1 else -1
        if a == 2:
            return 1 if (n & 7) in (1, 7) else -1
    sign = 1
    twos = (n & -n).bit_length() - 1
    if twos:
        if a % 2 == 0:
            return 0
        if twos % 2 and a % 8 in (3, 5):
            sign = -1
        n >>= twos
    a %= n
    while a:
        twos = (a & -a).bit_length() - 1
        if twos % 2 and n % 8 in (3, 5):
            sign = -sign
        a >>= twos
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def lucas_uv_mod(P, Q, k, n):
    """Return (U_k, V_k) modulo n by binary doubling, including k=0."""
    if n < 1 or k < 0:
        raise ValueError("Lucas modulus must be positive and index nonnegative")
    P, Q = P % n, Q % n
    u, following = 0, 1 % n  # U_j, U_(j+1), starting at j=0
    for bit in bin(k)[2:]:
        even = u * (2 * following - P * u) % n
        odd = (following * following - Q * u * u) % n
        if bit == "0":
            u, following = even, odd
        else:
            u, following = odd, (P * odd - Q * even) % n
    return u, (2 * following - P * u) % n


def _two_squares(n, divisors, limit):
    """Decide with a certificate or a complete search. A capped miss is unknown."""
    if limit is not None and (type(limit) is not int or limit < 0):
        raise ValueError("two_square_steps must be a nonnegative integer or None")
    result = {"value": None, "evidence": "budget exhausted", "witness": None,
              "obstructing_divisor": None, "tested": 0, "limit": limit}
    if n % 4 == 3:
        return dict(result, value=False, evidence="N is 3 modulo 4")
    for d in divisors:
        # A 3 mod 4 divisor coprime to its cofactor retains an inert prime
        # to odd multiplicity in n. This also works for a composite divisor.
        if d % 4 == 3 and gcd(d, n // d) == 1:
            return dict(result, value=False, evidence="coprime divisor is 3 modulo 4",
                        obstructing_divisor=d)
    total = isqrt(n // 2) + 1
    trials = total if limit is None else min(limit, total)
    for a in range(trials):
        remainder = n - a*a
        b = isqrt(remainder)
        if b*b == remainder:
            return dict(result, value=True, evidence="sum-of-squares witness",
                        witness=(a, b), tested=a + 1)
    if trials == total:
        return dict(result, value=False, evidence="complete search", tested=trials)
    return dict(result, tested=trials)


def _prime_pair(n, two_squares, divisors, trial_bound):
    """Consequences conditional on n being the product of two distinct odd primes."""
    if (n < 15 or n % 2 == 0 or isqrt(n)**2 == n
            or (not divisors and n <= trial_bound**2)
            or any(n % (d*d) == 0 for d in divisors)
            or (len(divisors) >= 2 and divisors[0]*divisors[1] != n)):
        return None
    if n % 4 == 3:
        pairs = [(1, 3)]
    elif two_squares is True:
        pairs = [(1, 1)]
    elif two_squares is False:
        pairs = [(3, 3)]
    elif divisors:
        r = divisors[0] % 4
        pairs = [(r, r)]
    else:
        pairs = [(1, 1), (3, 3)]
    low = n & 7
    sums = {(low + 1 - (r - 1)*(s - 1)) % 8 for r, s in pairs}
    return {"factor_residue_pairs_mod_4": pairs, "sum_mod_4": (low + 1) % 4,
            "possible_sum_mod_8": sorted(sums),
            "possible_r2": sorted({16 if pair == (1, 1) else 0 for pair in pairs})}


def _cubing(n, minus3):
    """Cubing on units, under the existing promise of two distinct primes > 3."""
    if minus3 is None or minus3["status"] == "outside_domain":
        return None
    label = minus3["under_semiprime_promise"]
    if label is None:
        sizes = [1, 9] if n % 3 == 1 else [3]
    else:
        sizes = [3 ** label["prime_residues_mod_3"].count(1)]
    return {"possible_kernel_sizes": sizes,
            "every_unit_is_a_cube": (sizes[0] == 1) if len(sizes) == 1 else None}


def measure_crossings(n, small_primes=(), *, minus3=None, moduli=DEFAULT_MODULI,
                      lucas_probe=None, two_square_steps=DEFAULT_TWO_SQUARE_STEPS, trial_bound=0):
    """Use earlier atlas divisors. trial_bound is the completed trial-division bound."""
    residues = {}
    for m in moduli:
        if type(m) is not int or m < 1:
            raise ValueError("crossing moduli must be positive integers")
        residues[str(m)] = n % m
    symbols = {str(a): kronecker(a, n) for a in CHARACTER_BASES}
    P, Q, k = (1, -1, n - symbols["5"]) if lucas_probe is None else lucas_probe
    u, v = lucas_uv_mod(P, Q, k, n)
    factor_pair = minus3["factor_pair"] if minus3 is not None else None
    divisors = tuple(dict.fromkeys(d for d in (*small_primes, *(factor_pair or ()))
                                  if 1 < d < n and n % d == 0))
    two_squares = _two_squares(n, divisors, two_square_steps)
    return {
        "residues": residues, "kronecker": symbols,
        "order_3_character_mod_7": (n % 7)**2 % 7,
        "cubing_under_minus3_promise": _cubing(n, minus3),
        "lucas": {"P": P, "Q": Q, "index": k, "U_mod_N": u, "V_mod_N": v},
        "two_squares": two_squares,
        "under_distinct_odd_prime_promise": _prime_pair(n, two_squares["value"], divisors, trial_bound),
    }


COSTS = {
    "model": "Schoolbook bit operations with b=bits(N), B=max(b, bits of supplied parameters and moduli), "
             "s=bits(index) (at least 1), K=number of moduli, C=13 bases, "
             "D=number of already known divisors, h=tested square coordinates.",
    "T_build": "0 (no generated index)",
    "T_setup": "O(B^2) to reduce the Lucas parameters. Existing atlas divisors and the minus3 observation "
               "are charged to their source, with O(1) reuse of the mod-3 label",
    "T_online": "O(K*B^2 + C*B^3 + s*b^2 + (1+D+h)*b^3) conservative. "
                "A chosen full square search has h <= 1+floor(sqrt(N/2)). The default has h <= 32.",
    "T_verify": "O(b^2) for a two-square witness, O(b^3) for a coprime-divisor obstruction. "
                "Replay the stated online cost for an exhaustive negative or to verify all outputs.",
    "S_index": "0 (fixed moduli and bases are program constants)",
    "S_peak": "O((1+K)*B + C + s + D*b) bits including outputs, excluding the rest of the atlas",
}
