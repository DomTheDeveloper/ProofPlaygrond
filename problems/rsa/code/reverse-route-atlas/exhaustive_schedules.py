#!/usr/bin/env python3
"""All fixed bit orders at widths three and four; known endpoints only.
Public byline: Dom the Developer.
"""
from itertools import permutations
from math import factorial
from pathlib import Path
import gzip
import json
import time
DATA = Path(__file__).resolve().parents[2] / 'artifacts' / 'reverse-route-atlas'


def route(N, target, order):
    words, current = [N], N
    for bit in order:
        if (N ^ target) >> bit & 1:
            current ^= 1 << bit
            words.append(current)
    assert current == target and len(words)-1 == (N ^ target).bit_count()
    return words


def audit(cases, n, encoding):
    started, valid = time.perf_counter(), []
    for order in permutations(range(2*n)):
        seen, okay = 0, True
        for item in cases:
            for word in route(item['N'], item[encoding]['target'], order):
                if seen >> word & 1:
                    okay = False
                    break
                seen |= 1 << word
            if not okay:
                break
        if okay:
            valid.append(list(order))
    return dict(n=n, encoding=encoding, all_orders=factorial(2*n),
                valid_order_count=len(valid), valid_orders=valid,
                elapsed_seconds=time.perf_counter()-started)


def main():
    with gzip.open(DATA/'route_catalog.jsonl.gz', 'rt') as file:
        records = [json.loads(line) for line in file]
    results = [audit([r for r in records if r['n'] == n], n, encoding)
               for n in (3, 4) for encoding in ('raw', 'separated')]
    assert [r['valid_order_count'] for r in results] == [42, 0, 0, 0]
    selected, occupied, next_word = [], set(), {}
    order = [1, 4, 5, 2, 3]
    for item in records:
        if item['n'] != 3:
            continue
        words = route(item['N'], item['raw']['target'], order)
        assert not occupied.intersection(words)
        occupied.update(words)
        next_word.update(zip(words, words[1:]))
        selected.append(dict(p=item['p'], q=item['q'], N=item['N'],
                             target=item['raw']['target'], path=words))
    assert len(occupied) == 23 and len(next_word) == 17
    for item in selected:
        current = item['N']
        for _ in range(4):
            current = next_word.get(current, current)
        assert current == item['target']
    flip_sets = {i:sorted(w for w,v in next_word.items() if w ^ v == 1 << i)
                 for i in range(1, 6)}
    positive = dict(n=3, order=order, routes=selected, occupied_words=23,
                    active_edges=17, maximum_route_length=4,
                    transition='w XOR sum(2^i * [w in S_i], i=1..5)',
                    flip_sets=flip_sets, four_iterations_verified=True)
    (DATA/'order_search.json').write_text(json.dumps(results, indent=2)+'\n')
    (DATA/'positive_schedule.json').write_text(json.dumps(positive, indent=2)+'\n')
    print(json.dumps([{k:v for k,v in r.items() if k != 'valid_orders'}
                      for r in results], indent=2))


if __name__ == '__main__':
    main()
