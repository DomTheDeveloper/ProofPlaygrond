"""Reproduce a named group from products alone, or regenerate the seeded fresh inputs."""
import argparse
import json
from pathlib import Path
from random import Random
from sympy import isprime
from jump_eval import evaluate
from giant_regulator import giant_regulator

SEED = 2026112807


def sampled_products():
    rng = Random(SEED)
    def prime(bits, residue):
        while True:
            candidate=8*rng.randrange(3<<(bits-5),1<<(bits-3))+residue
            if isprime(candidate):
                return candidate
    for a,b in ((1,3),(1,7),(5,3),(5,7))*2:
        yield 'fresh80',prime(40,a)*prime(40,b)
    for bits in (104,112):
        yield 'fresh'+str(bits),prime(bits//2,5)*prime(bits//2,7)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('group',choices=('inputs','old80','example80','fresh80','old96','fresh104','fresh112','large'))
    args=ap.parse_args()
    if args.group=='inputs':
        for group,n in sampled_products():
            print(group,n,flush=True)
    else:
        records=json.loads(Path(__file__).with_name('jump_results.json').read_text())['cases']
        for record in records:
            if record['group']!=args.group:
                continue
            if args.group=='large':
                result=giant_regulator(record['n'],*record['coverage_budgets'])
                print('strict R lower bound',result.lower_bound,flush=True)
            else:
                print(json.dumps(evaluate(record['n'],**record['solver_options'])),flush=True)
