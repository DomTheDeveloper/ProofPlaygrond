"""Scan all scheduled fields on number 15 and keep the GMP product receipts."""
import argparse
import json
import subprocess
from math import gcd
from pathlib import Path
from center import schedule

HERE = Path(__file__).resolve().parent


def run(binary, budget):
    n = int(json.loads((HERE / 'number-15.json').read_text())['n'])
    runs = []
    for prime, helper, m in schedule(739):
        assert gcd(n, m) == 1
        result = subprocess.run([str(binary), str(budget), str(m)], input=f'{n}\n', text=True,
                                check=True, capture_output=True)
        row = json.loads(result.stdout)
        assert gcd(int(row['product_mod_n']), n) == int(row['product_gcd'])
        width = [int(row[k]).bit_length() + row['binary_shift'] for k in
                 ('denominator_lower_mantissa', 'denominator_upper_mantissa')]
        row.update(index_prime=prime, helper=helper, denominator_bit_interval=width)
        runs.append(row)
    return dict(n=str(n), per_field_budget=budget, runs=runs, positions=sum(r['checked'] for r in runs),
                fields=len(runs), reflections=sum(r['center_hits'] for r in runs),
                proper_factors=[r['factor'] for r in runs if int(r['factor']) > 1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--budget', type=int, default=200000)
    opts = parser.parse_args()
    print(json.dumps(run(opts.binary.resolve(), opts.budget), indent=2))
