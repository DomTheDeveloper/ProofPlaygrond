#!/usr/bin/env python3
"""Fixed synthetic subset-product counting certificates, standard library only.

All components and thresholds are supplied below. There is no unknown target,
factor-recovery routine, network activity, or command-line problem input.
"""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import prod, isqrt
from pathlib import Path
import json
import platform
import time


def subset_products(components):
    values = [1]
    for u in components:
        values += [a * u for a in values]
    return values


def quantized_histogram(components, resolution):
    weights = [(u ** resolution).bit_length() - 1 for u in components]
    counts = [1]
    additions = 0
    for w in weights:
        new = [0] * (len(counts) + w)
        for i, c in enumerate(counts):
            if c:
                new[i] += c
                new[i + w] += c
                additions += 2
        counts = new
    prefix = []
    s = 0
    for c in counts:
        s += c
        prefix.append(s)
    return weights, counts, prefix, additions


def certified_bounds(prefix, r, resolution, threshold):
    assert threshold >= 0 and r >= 1
    t = ((2 * threshold + 1) ** resolution).bit_length() - 1 - resolution
    def cumulative(i):
        if i < 0:
            return 0
        return prefix[min(i, len(prefix) - 1)]
    lower = cumulative(t-r)
    upper = cumulative(t)
    return lower, upper, t


def lex_count(components, threshold):
    p = 1
    for u in components:
        assert u > p
        p *= u
    if threshold < 1:
        return 0
    total = 0
    for j in range(len(components)-1, -1, -1):
        if threshold >= components[j]:
            total += 1 << j
            threshold //= components[j]
    return total + 1


def interval_automaton(bits, lower, upper):
    """Active comparison states; unreachable/rejecting states are omitted."""
    assert 0 <= lower <= upper < 1 << bits
    states = {(0, 0): 1}
    widths = [1]
    for j in range(bits-1, -1, -1):
        lb = (lower >> j) & 1
        ub = (upper >> j) & 1
        new = {}
        for (cl, cu), number in states.items():
            for bit in (0, 1):
                nl = cl if cl else (bit > lb) - (bit < lb)
                nu = cu if cu else (bit > ub) - (bit < ub)
                if nl < 0 or nu > 0:
                    continue
                new[nl, nu] = new.get((nl, nu), 0) + number
        states = new
        widths.append(len(states))
        assert len(states) <= 3
    return sum(states.values()), widths


def main():
    started = time.perf_counter()
    counts = dict(histogram_equalities=0, count_brackets=0,
                  classified_assignment_checks=0, dyadic_nesting_checks=0,
                  exact_window_certificates=0, margin_implications=0,
                  lex_order_comparisons=0, lex_count_checks=0,
                  interval_automata=0, large_family_queries=0)
    prime_list = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
                  59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131)
    families = [prime_list[:r] for r in range(1,13)]
    families += [(4,9,25,49), (8,27,125,343), (2,5,11,113)]
    resolutions = (1,2,4,8,16,32,64,128)
    max_states = 0
    for components in families:
        r = len(components)
        values = subset_products(components)
        sorted_values = sorted(values)
        m = prod(components)
        thresholds = sorted(set((0,1,2,3,5,10,31,99,isqrt(m),m//2,m,m+5)))
        previous = {}
        for resolution in resolutions:
            weights, histogram, prefix, _ = quantized_histogram(components, resolution)
            max_states = max(max_states, len(histogram))
            sums = [0]
            for w in weights:
                sums += [v+w for v in sums]
            reference = Counter(sums)
            assert all(histogram[i] == reference.get(i,0) for i in range(len(histogram)))
            assert prefix[-1] == 2**r
            counts['histogram_equalities'] += 1
            for threshold in thresholds:
                lower, upper, t = certified_bounds(prefix, r, resolution, threshold)
                actual = bisect_right(sorted_values, threshold)
                assert lower <= actual <= upper
                counts['count_brackets'] += 1
                if lower == upper:
                    assert lower == actual
                    counts['exact_window_certificates'] += 1
                if threshold in previous:
                    old_lo, old_hi = previous[threshold]
                    assert old_lo <= lower <= upper <= old_hi
                    counts['dyadic_nesting_checks'] += 1
                previous[threshold] = (lower, upper)
                for a, w in zip(values, sums):
                    if w <= t-r:
                        assert a <= threshold
                        counts['classified_assignment_checks'] += 1
                    if w >= t+1:
                        assert a > threshold
                        counts['classified_assignment_checks'] += 1

    # Exact sufficient gap test: |log2(a/tau)| >= r/Q, expressed using powers.
    for components in ((2,5,11), (4,9,25), (2,5,11,113)):
        r = len(components)
        values = subset_products(components)
        for resolution in (1,2,4,8,16,32):
            _, _, prefix, _ = quantized_histogram(components, resolution)
            for threshold in (0,1,3,10,40):
                center = (2*threshold+1)**resolution
                separated = all(((2*a)**resolution)*(1 << r) <= center or
                                (2*a)**resolution >= center*(1 << r) for a in values)
                if separated:
                    lo, hi, _ = certified_bounds(prefix, r, resolution, threshold)
                    assert lo == hi
                    counts['margin_implications'] += 1

    # A genuine coprime prime-power family with multiplicative domination.
    lex_examples = []
    for r in range(1,9):
        components = []
        m = 1
        for base in prime_list[:r]:
            u = base
            while u <= m:
                u *= base
            components.append(u)
            m *= u
        values = subset_products(components)
        assert values == sorted(values)
        counts['lex_order_comparisons'] += max(0,len(values)-1)
        thresholds = sorted(set([0,1,m,m+1]+values+[a-1 for a in values]))
        for threshold in thresholds:
            assert lex_count(components, threshold) == bisect_right(values, threshold)
            counts['lex_count_checks'] += 1
        max_width = 0
        intervals = [(0,2**r-1), (0,0), (2**r-1,2**r-1)]
        if r >= 3:
            intervals += [(1,2**r-2), (2,2**r-3)]
        if r >= 5:
            intervals += [(5,25)]
        for lo,hi in intervals:
            amount,widths = interval_automaton(r,lo,hi)
            assert amount == hi-lo+1
            actual_lower = values[lo]
            actual_upper = values[hi]
            assert lex_count(components, actual_upper)-lex_count(components, actual_lower-1) == amount
            counts['interval_automata'] += 1
            max_width = max(max_width,max(widths))
        lex_examples.append(dict(components=r,multiplier_bits=m.bit_length(),
                                 assignments=2**r,largest_checked_width=max_width))

    # Many assignments but modest fixed thresholds. Direct checking of the
    # integers <=T is an independent reference, using the supplied squarefree M.
    # This range is also easy for ordinary pruning; this is not a speed record.
    components = prime_list
    m = prod(components)
    large_examples = []
    for resolution in (1,2,4,8,16,32,64,128,256,512):
        _, histogram, prefix, additions = quantized_histogram(components,resolution)
        max_states = max(max_states,len(histogram))
        rows = []
        for threshold in (3,10,100,1000):
            lower,upper,_ = certified_bounds(prefix,len(components),resolution,threshold)
            actual = sum(m % a == 0 for a in range(1,threshold+1))
            assert lower <= actual <= upper
            counts['large_family_queries'] += 1
            rows.append(dict(threshold=threshold,lower=lower,upper=upper,
                             exact_reference=actual,certified_exact=lower==upper))
        large_examples.append(dict(resolution=resolution,states=len(histogram),
                                   count_additions=additions,queries=rows))

    result = dict(status='all exact assertions passed',counts=counts,
                  largest_dense_state_space=max_states,
                  large_family=dict(components=32,assignments=2**32,
                                    multiplier_bits=m.bit_length(),examples=large_examples),
                  superincreasing_examples=lex_examples,
                  scope='Supplied synthetic finite families only; no unknown-factor recovery.',
                  limitations=['Resolution can be exponential in the input bit length.',
                               'The large-family small-cutoff range is also easy by ordinary pruning.',
                               'Superincreasing component magnitudes grow exponentially with component count.'],
                  python=platform.python_version(),
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  elapsed_seconds=time.perf_counter()-started)
    Path(__file__).with_name('results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
