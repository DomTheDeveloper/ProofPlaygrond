"""Check exact maximum multiplicative persistence for 2 through 6 base-60 digits."""
from array import array
from bisect import bisect_left
from functools import lru_cache
from heapq import merge
from itertools import groupby, repeat
from operator import mul

BASE = 60

def digit_product(n):
    if n == 0:
        return 0
    result = 1
    while n:
        n, digit = divmod(n, BASE)
        result *= digit
    return result

@lru_cache(maxsize=32768)
def persistence(n):
    return 0 if n < BASE else 1 + persistence(digit_product(n))

def contains(sorted_values, value):
    i = bisect_left(sorted_values, value)
    return i < len(sorted_values) and sorted_values[i] == value

def maxima(max_width=6):
    # Ordered arrays keep large levels compact. A zero digit gives depth one.
    reachable = [array('Q', [1])]
    for width in range(1, max_width + 1):
        previous = reachable[-1]
        streams = [map(mul, repeat(digit), previous) for digit in range(1, BASE)]
        products = array('Q', (v for v, group in groupby(merge(*streams))))
        reachable.append(products)
        if width == 1:
            continue
        depth, product = -1, None
        for value in products:
            score = persistence(value)
            if score > depth:
                depth, product = score, value
        residual = product
        digits = []
        for positions in range(width, 0, -1):
            for digit in range(1, BASE):
                if residual % digit == 0 and contains(reachable[positions - 1], residual // digit):
                    digits.append(digit)
                    residual //= digit
                    break
        integer = 0
        for digit in digits:
            integer = BASE * integer + digit
        assert len(digits) == width and residual == 1 and persistence(integer) == depth + 1
        yield width, len(products), depth + 1, digits

if __name__ == '__main__':
    for width, count, maximum, digits in maxima():
        print(width, count, maximum, digits, flush=True)
