"""Statistics for equiprobable input pairs. A collision is tested by exact keys."""
from collections import Counter
from math import fsum, log2

import numpy as np

from .catalogue import catalogue
from .data import write_rows


def metrics(size, histogram):
    # histogram[m] = number of distinct values with precisely m preimages.
    singletons = histogram.get(1, 0)
    log_size = log2(size)
    lost_bits = fsum(count*m*log2(m) for m, count in histogram.items()) / size
    return dict(distinct=sum(histogram.values()), singleton_pairs=singletons,
                unique_pct=round(100*singletons/size, 9),
                info_retained_pct=round(100*(1-lost_bits/log_size), 9),
                mean_preimage=round(sum(m*m*count for m,count in histogram.items())/size, 9),
                lossless=singletons == size)


def run_catalogue(pairs, out):
    rows = []
    witnesses = {}
    for index, spec in enumerate(catalogue(), 1):
        counts = Counter()
        first = {}
        for p, q in pairs:
            value = spec.key(p, q)
            if spec.inverse and spec.inverse(value) != (p, q):
                raise AssertionError((spec.formula, p, q, value))
            if value in first and spec.formula not in witnesses:
                witnesses[spec.formula] = (str(value), first[value], (p,q))
            first.setdefault(value, (p,q))
            counts[value] += 1
        rows.append(dict(id=f"F{index:03d}", formula=spec.formula, family=spec.family,
                         from_N_alone=spec.from_N_alone, inversion=spec.inversion,
                         **metrics(len(pairs), Counter(counts.values())),
                         inverse_formula=spec.inverse_formula))
    write_rows(out / "catalogue.csv", rows)
    write_rows(out / "collisions.csv", [dict(formula=name, key=v, p1=x[0], q1=x[1], p2=y[0], q2=y[1])
                                        for name,(v,x,y) in witnesses.items()])
    return rows


def array_metrics(values):
    _, sizes = np.unique(values, return_counts=True)
    mult, freq = np.unique(sizes, return_counts=True)
    return metrics(len(values), dict(zip(mult.tolist(), freq.tolist())))
