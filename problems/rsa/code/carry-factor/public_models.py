"""Product-only guesses. The empirical model learns on separately supplied fixtures."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from math import isqrt

from carry_math import correct_edges


def contexts(n, width):
    # Five neighboring product bits and a position class. Use specific classes near
    # the endpoints since the first and last multiplication columns are short.
    stop = 2 * (width - 1)
    for j in range(2, stop):
        distance = min(j, stop - j)
        if distance < 7:
            region = -j if j < stop // 2 else -16 - (stop - j)
        else:
            region = 8 * j // stop
        yield j, (region, (n >> (j - 2)) & 31)


def train(cases):
    table = defaultdict(lambda: [0, 0])
    for n, width, truth in cases:
        for j, key in contexts(n, width):
            tally = table[key]
            tally[0] += 1
            tally[1] += (truth >> j) & 1
    return dict(table)


def predict(n, width, model):
    guess = 0
    for j, key in contexts(n, width):
        total, ones = model.get(key, (0, 0))
        if 2 * ones > total:
            guess |= 1 << j
    return correct_edges(n, width, guess)


def ranked_masks(n,width,model,limit=8):
    """Top masks under the independent-column score, using exact rational odds."""
    if limit < 1:
        return []
    best = predict(n,width,model)
    penalties = []
    for j,key in contexts(n,width):
        total,ones = model.get(key,(0,0))
        a,b = ones+1,total-ones+1
        penalties.append((Fraction(max(a,b),min(a,b)),j))
    penalties.sort()
    result = [best]
    if not penalties:
        return result
    weight,bit = penalties[0]
    heap = [(weight,0,best^(1<<bit))]
    while heap and len(result)<limit:
        penalty,i,mask=heappop(heap)
        result.append(mask)
        if i+1 < len(penalties):
            weight,bit=penalties[i+1]
            new=mask^(1<<bit)
            heappush(heap,(penalty*weight,i+1,new))
            heappush(heap,(penalty*weight/penalties[i][0],i+1,new^(1<<penalties[i][1])))
    return result


@lru_cache(maxsize=None)
def high_words(bits):
    """At most 20 representative positions, plus their intervals and complements."""
    if bits <= 0:
        return (0,)
    positions = tuple(sorted({i * (bits - 1) // 19 for i in range(20)}))
    all_ones = (1 << bits) - 1
    words = {0}
    for weight in (1, 2, 3):
        for subset in combinations(positions, weight):
            words.add(sum(1 << i for i in subset))
    for a in positions:
        for b in positions:
            if a <= b:
                words.add(((1 << (b - a + 1)) - 1) << a)
    return tuple(sorted(words | {all_ones ^ w for w in words}))


@lru_cache(maxsize=None)
def low_traces(residue, modulus):
    return tuple(sorted({(r + residue * pow(r, -1, modulus)) % modulus
                         for r in range(1, modulus, 2)}))


def trace_split(n, width, total):
    delta = total * total - 4 * n
    root = isqrt(delta)
    if root * root == delta:
        a, b = (total - root) // 2, (total + root) // 2
        if a > 1 and a * b == n and a.bit_length() == b.bit_length() == width:
            return a, b
    return None


def near_center_factor(n, width, budget):
    """Visit eligible sums from ceil(2 sqrt(N)) upward within the same test budget."""
    modulus = 1 << min(6, width - 1)
    allowed = low_traces(n % modulus, modulus)
    lower = isqrt(4 * n - 1) + 1
    upper = (4 << (width-1)) - 2
    start = lower - lower % modulus
    used = 0
    while start <= upper and used < budget:
        for residue in allowed:
            total = start + residue
            if total < lower or total > upper:
                continue
            if used == budget:
                return None
            used += 1
            pair = trace_split(n,width,total)
            if pair:
                return pair
        start += modulus
    return None


def scalar_factor(n, width):
    """Use N alone. Search a bounded dictionary for the coarse two-digit carry."""
    base = 1 << (width - 1)
    known = n // base + base
    low_bits = min(6, width - 1)
    modulus = 1 << low_bits
    lows = sorted({(known - t) % modulus for t in low_traces(n % modulus, modulus)})
    trials = 0
    # Only trace sums in [ceil(2*sqrt(N)), 4B-2] can occur.
    min_sum = isqrt(4 * n - 1) + 1
    min_carry = max(0, known - (4 * base - 2))
    max_carry = min(base - 1, known - min_sum)
    for high in high_words(width - 1 - low_bits):
        start = high * modulus
        if start > max_carry:
            break
        if start + modulus <= min_carry:
            continue
        for low in lows:
            c = start + low
            if not min_carry <= c <= max_carry:
                continue
            s = known - c
            trials += 1
            pair = trace_split(n,width,s)
            if pair:
                return pair, trials
    return None, trials
