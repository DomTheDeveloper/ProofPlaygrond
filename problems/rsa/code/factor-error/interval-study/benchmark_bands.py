"""Blind benchmark. Plans and searches receive only N and the factor bit length."""
import csv
import json
import sys
from pathlib import Path
from statistics import median
from factor_bands import plan_halves, sign_from_plan

here = Path(__file__).resolve().parent
budgets = (4096, 65536)


def evaluate(product_bits):
    samples = (here / 'data' / f'products-{product_bits}.txt').read_text().splitlines()
    details = []
    for row in samples:
        n_hex, p_hex = row.split()
        n, bits = int(n_hex, 16), product_bits // 2
        sides = plan_halves(n, bits, 5)
        # Exhaust on smaller cases. The largest sweeps have a fixed work budget.
        result = sign_from_plan(sides, None if product_bits <= 64 else max(budgets))
        p = int(p_hex, 16)
        actual = (p**4 << (2*bits)) > n**3
        assert result.above is None or result.above == actual
        assert result.factor is None or (result.factor == p and n % p == 0)
        details.append([n_hex, result.above, result.factor, result.checks,
                        result.chosen_side_cost, actual])
    with (here/'data'/f'bench-{product_bits}.csv').open('w',newline='') as fp:
        writer = csv.writer(fp)
        writer.writerow(('N_hex','above','found_p','levels_tested','cheaper_half_levels','true_above'))
        writer.writerows(details)
    summary = {'product_bits':product_bits, 'products':len(details),
               'certified':sum(row[1] is not None for row in details),
               'verified_factor_in_tested_half':sum(row[2] is not None for row in details),
               'certified_by_exclusion':sum(row[1] is not None and row[2] is None for row in details),
               'wrong':sum(row[1] is not None and row[1]!=row[-1] for row in details),
               'median_checks_to_result_or_stop':median(row[3] for row in details),
               'median_cheaper_half_levels':median(row[4] for row in details)}
    for budget in budgets:
        summary[f'certified_with_{budget}'] = sum(
            row[1] is not None and row[3] <= budget for row in details)
    print(json.dumps(summary),flush=True)
    (here/'data'/f'bench-{product_bits}.json').write_text(json.dumps(summary,indent=2)+'\n')

if __name__ == '__main__':
    for size in map(int, sys.argv[1:]):
        evaluate(size)
