"""Count padded early hits at fixed small prime rows in the balanced strip."""
from bisect import bisect_left, bisect_right
import json

from rank_controls import primes_upto
from rank_search import coverage


def measure(q, primes, budgets):
    possible = primes[bisect_left(primes, (4*q+2)//3):bisect_right(primes, 3*q//2)]
    earliest = {b: 0 for b in budgets}
    for p in possible:
        for b in budgets:
            stage, starts = coverage(p*q, b)
            # Only q can be a nonunit up to the integer square root in this strip.
            j = bisect_right(starts, q) - 1
            if j >= 0 and q < starts[j] + stage.width:
                earliest[b] += 1
                break
    return {"q": q, "eligible_p": len(possible),
            "hits_by_budget": {b: sum(earliest[t] for t in budgets if t <= b) for b in budgets}}


if __name__ == "__main__":
    primes = primes_upto(1600000)
    qs = [primes[bisect_right(primes, 2**j)] for j in (12, 16, 20)]
    print(json.dumps([measure(q, primes, (1, 2, 4, 8, 16)) for q in qs], indent=2))
