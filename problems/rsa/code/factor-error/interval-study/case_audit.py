"""Compute exact geometric coverage, verify each checked line, export intervals."""
import csv
import gzip
import json
from pathlib import Path
from math import log2
from time import perf_counter
from factor_bands import factor_limits, plan_halves

here = Path(__file__).resolve().parent
budgets = (0, 1, 8, 32)


def odds(lo, hi):
    return (hi + 1)//2 - lo//2


def audit(n, known_p=None, interval_file=None):
    bits = n.bit_length() // 2
    lo, hi = factor_limits(n, bits)
    t0 = perf_counter()
    # Two halves, each split ten times, form the 2,048 disjoint cells.
    sides = plan_halves(n, bits, 10, slope="tangent")
    coverage = dict.fromkeys(budgets, 0)
    checks = hits = cells = 0
    for side in sides:
        for band in side:
            factor, used = band.test(max(budgets))
            checks += used
            hits += factor is not None
            cells += 1
            for budget in budgets:
                interval = band.covered_interval(budget)
                if interval:
                    coverage[budget] += odds(*interval)
                    if known_p is not None and interval[0] <= known_p <= interval[1]:
                        assert factor == known_p
                if interval_file and budget == 32:
                    interval_file.writerow([cells, band.lo, band.hi, band.a, band.b, used,
                                            interval[0] if interval else '', interval[1] if interval else '',
                                            factor if factor else ''])
    t1 = perf_counter()
    optimized = plan_halves(n, bits, 10, slope="fewest")
    cheap_cost = min(sum(band.cost for band in side) for side in optimized)
    total = odds(lo, hi)
    return {'cells':cells, 'checks_through_budget_32':checks, 'factors_found':hits,
            'coverage_odd':coverage, 'odd_positions':total,
            'fraction_odd':{k:v/total for k,v in coverage.items()},
            'log2_odd_coverage':{k:log2(v) if v else None for k,v in coverage.items()},
            'cheaper_half_full_cost':cheap_cost,'cheaper_half_log2_cost':log2(cheap_cost) if cheap_cost else None,
            'time_tangent_s':t1-t0, 'time_planning_fewest_s':perf_counter()-t1}


def main():
    cases = json.loads((here/'cases.json').read_text())
    out = {}
    for case, item in cases.items():
        n = int(item['N'])
        if case == '21':
            with gzip.open(here/'case21_intervals.csv.gz','wt',newline='') as fp:
                writer=csv.writer(fp)
                writer.writerow(('cell','cell_lo','cell_hi','a','b','tested','covered_lo','covered_hi','factor'))
                out[case] = audit(n, interval_file=writer)
        else:
            out[case] = audit(n, int(item['p']))
        data = out[case]
        print(case,'checks',data['checks_through_budget_32'],'hits',data['factors_found'],
              'odd coverage in bits',data['log2_odd_coverage'],'fraction',data['fraction_odd'],
              'full cheaper half bits',data['cheaper_half_log2_cost'], 'seconds',data['time_tangent_s'],flush=True)
    (here/'case_results.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__ == '__main__':
    main()
