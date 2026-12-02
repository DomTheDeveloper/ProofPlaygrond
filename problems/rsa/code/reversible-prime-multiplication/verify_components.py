#!/usr/bin/env python3
"""Bounded independent semantic checks for the hardwired-factor compiler.

By Dom the Developer. The multiplier is supplied, not recovered.
Expected outputs use integer arithmetic, independently of gate synthesis.
"""

import json
from known_odd_factor_circuit import evaluate, increment, mcx, synthesize


def verify():
    mcx_cases = 0
    for control_count in range(9):
        target, borrowed = control_count, control_count + 1
        gates = []
        mcx(tuple(range(control_count)), target, borrowed, gates)
        mask = (1 << control_count) - 1
        for state in range(1 << (control_count + 2)):
            expected = state ^ (1 << target) if state & mask == mask else state
            assert evaluate(gates, state) == expected
            mcx_cases += 1

    increment_cases = 0
    for width in range(1, 7):
        bits = tuple(range(width))
        mask = (1 << width) - 1
        borrowed = width + 1
        for offset in range(width):
            for control in (None, width):
                gates = []
                increment(control, bits, offset, borrowed, gates)
                for state in range(1 << (width + 2)):
                    enabled = control is None or ((state >> control) & 1)
                    value = ((state & mask) + ((1 << offset) if enabled else 0)) & mask
                    expected = (state & ~mask) | value
                    assert evaluate(gates, state) == expected
                    increment_cases += 1

    odd_factor_cases = 0
    for k in range(2, 6):
        for constant in range(1, 1 << k, 2):
            gates = synthesize(k, constant)
            for controls, target in gates:
                assert len(controls) <= 2
                assert len(set(controls + (target,))) == len(controls) + 1
                assert all(0 <= wire < 2 * k for wire in controls + (target,))
            for p in range(1, 1 << k, 2):
                encoded = (p << k) + constant
                product = p * constant
                assert evaluate(gates, encoded) == product
                assert evaluate(reversed(gates), product) == encoded
                odd_factor_cases += 1

    return {
        "status": "passed",
        "scope": "Small arithmetic component checks; the multiplier is supplied.",
        "borrowed_wire_mcx_cases": mcx_cases,
        "controlled_and_uncontrolled_increment_cases": increment_cases,
        "all_odd_constant_factor_cases_k2_to_k5": odd_factor_cases,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
