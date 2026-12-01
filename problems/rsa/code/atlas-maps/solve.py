#!/usr/bin/env python3
"""Direct verified factor-recovery entry point: from solve import solve."""
import argparse
import json
from time import perf_counter

from factor_solver import SolverBudget, solve_factor


def solve(x, **kwargs):
    """Return a verified proper split or a precise bounded-search outcome."""
    return solve_factor(x, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('N', type=int)
    parser.add_argument('--budget', type=json.loads, help='JSON SolverBudget field overrides')
    parser.add_argument('--sum-interval', nargs=2, type=int, metavar=('LOW', 'HIGH'))
    parser.add_argument('--next-sum', type=int, help='inclusive continuation point from a prior result')
    parser.add_argument('--hint', type=json.loads, help='explicit rounded-hint object, if supplied')
    parser.add_argument('--seconds', type=float, help='optional cooperative wall-clock cap')
    parser.add_argument('--measure', action='store_true', help='include actual timing measurements')
    args = parser.parse_args()
    if args.seconds is not None and args.seconds < 0:
        parser.error('--seconds must be nonnegative')
    deadline = None if args.seconds is None else perf_counter() + args.seconds
    try:
        result = solve(args.N, budget=args.budget, sum_interval=args.sum_interval,
                       next_sum=args.next_sum, hint=args.hint, deadline=deadline, measure=args.measure)
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
