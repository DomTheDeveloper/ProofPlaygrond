"""Reproduce the range-count census. Factors are used only to generate and check cases."""

from collections import Counter
from math import isqrt
import json

from prefix_rank import PrefixRank, StreamedRank, balanced_window, compress_on_window
from verify_cutoff import primes_through


def count_census():
    limit = 10**6
    primes = primes_through(isqrt(2*limit))
    auxiliary = primes_through(53)[1:]
    sizes = Counter()
    maximum_entries = maximum_proposed = largest_window = prefixes = builds = entries = 0
    hardest = None
    cases = 0
    for q in primes:
        if not 101 <= q < isqrt(limit):
            continue
        for p in primes:
            if p <= q:
                continue
            n = p*q
            if p > 2*q or n > limit:
                break
            low, high = balanced_window(n)
            rank, stats = compress_on_window(n, low, high, auxiliary, guaranteed_survivor=True)
            # Three rank calls certify every prefix by monotonicity without scanning a window.
            u = (p+q)//2
            assert rank.count(low, high) == 1
            assert rank.count(low, u-1) == 0 and rank.count(low, u) == 1
            midpoint = (low + high)//2
            assert rank.count(low, midpoint) == int(u <= midpoint)
            cases += 1
            sizes[len(rank.primes)] += 1
            prefixes += high-low+1
            largest_window = max(largest_window, high-low+1)
            builds += stats["rank_builds"]
            entries += stats["total_final_list_entries_built"]
            maximum_proposed = max(maximum_proposed, stats["largest_plan_entries"])
            if rank.entries > maximum_entries:
                maximum_entries = rank.entries
                hardest = dict(n=n, window=[low, high], primes=rank.primes,
                               left=len(rank.left), right=len(rank.right),
                               midpoint=midpoint, count=rank.count(low, midpoint))
    assert cases == 7883
    return dict(inputs=cases, prefixes_certified=prefixes, largest_window=largest_window,
                selected_prime_count=dict(sorted(sizes.items())), total_rank_builds=builds,
                final_list_entries_across_all_builds=entries,
                max_trial_plan_entries=maximum_proposed, max_final_plan_entries=maximum_entries,
                largest_final_example=hardest)


def edge_checks():
    cases = 0
    for n in (1, 2, 101, 143, 527):
        for primes in ((), (3,), (3, 5), (3, 5, 7)):
            rank = PrefixRank(n, primes)
            streamed = StreamedRank(n, primes)
            squares = [{v*v % p for v in range(p)} for p in primes]
            for lo in (-212, -17, 0, 13, 207):
                for hi in (lo-1, lo, lo+6, lo+103, lo+311):
                    expected = sum(all((u*u-n) % p in s for p, s in zip(primes, squares))
                                   for u in range(lo, hi+1))
                    assert rank.count(lo, hi) == streamed.count(lo, hi) == expected
                    compressed, _ = compress_on_window(n, lo, hi, primes)
                    for x in (lo-1, (lo+hi)//2, hi):
                        assert compressed.count(lo, x) == rank.count(lo, x)
                    cases += 1
    return cases


def worked_examples():
    n = 2_016_991
    low, high = balanced_window(n)
    cuts = [1463, 1503, 1504, high]
    out = []
    for bound in (7, 11, 19, 23):
        primes = primes_through(bound)[1:]
        plan = PrefixRank(n, primes)
        streamed = StreamedRank(n, primes)
        counts = [plan.count(low, x) for x in cuts]
        assert [streamed.count(low, x) for x in cuts] == counts
        out.append(dict(cutoff=bound, counts=counts, two_list_entries=plan.entries,
                        four_list_entries=streamed.entries))
    # Use whole periods plus a previously checked tail. The endpoint has 101 digits.
    base = PrefixRank(n, (3, 5, 7))
    streamed = StreamedRank(n, (3, 5, 7))
    periods = 10**98
    stop = 1463 + periods * base.modulus
    expected = periods*base.period_count + out[0]["counts"][0]
    assert base.count(low, stop) == streamed.count(low, stop) == expected
    return dict(n=n, window=[low, high], queried_endpoints=cuts, results=out,
                wide_endpoint=str(stop), wide_count=str(expected))


if __name__ == "__main__":
    print(json.dumps(dict(edge_comparisons=edge_checks(), examples=worked_examples(), census=count_census()), indent=2))
