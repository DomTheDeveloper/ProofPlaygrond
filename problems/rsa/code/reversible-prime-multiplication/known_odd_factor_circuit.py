"""Bounded verifier for a hardwired odd-factor reversible circuit construction.

The multiplier c is explicitly supplied during synthesis. This does not solve
the width-only circuit conjecture or recover an unknown multiplier.
"""

from collections import Counter
from math import isqrt


def mcx(controls, target, dirty, gates):
    """Append a multi-controlled NOT using one restored borrowed bit."""
    controls = tuple(controls)
    assert len(set(controls + (target, dirty))) == len(controls) + 2
    if len(controls) <= 2:
        gates.append((controls, target))
        return
    split = (len(controls) + 1) // 2
    a, b = controls[:split], controls[split:]
    for _ in range(2):
        mcx(a, dirty, b[0], gates)
        mcx((dirty,) + b, target, a[0], gates)


def increment(control, bits, offset, dirty, gates):
    """Add 2**offset to bits, optionally controlled by a separate bit."""
    for j in range(len(bits) - 1, offset - 1, -1):
        controls = (() if control is None else (control,)) + bits[offset:j]
        mcx(controls, bits[j], dirty, gates)


def synthesize(k, c):
    assert k >= 2 and 1 <= c < 1 << k and c % 2
    gates = []
    # Clear the promised low field c and swap the two k-bit fields.
    for i in range(k):
        if (c >> i) & 1:
            gates.append(((), i))
    for i in range(k):
        gates += [((i,), i + k), ((i + k,), i), ((i,), i + k)]
    # Bit zero is the odd-p parity bit; use it as restored dirty workspace.
    bits = tuple(range(1, 2 * k))
    m = len(bits)
    modulus = 1 << m
    coefficient = 1
    for a in range(1, m):
        if ((coefficient ^ c) >> a) & 1:
            # Multiply the active m-bit word by 1+2**a modulo2**m.
            # Descending sources retain their original values until used.
            for i in range(m - a - 1, -1, -1):
                increment(bits[i], bits, i + a, 0, gates)
            coefficient = coefficient * (1 + (1 << a)) % modulus
    assert coefficient == c
    # (c*(p-1)/2)+(c-1)/2=(c*p-1)/2.
    addend = (c - 1) // 2
    for a in range(m):
        if (addend >> a) & 1:
            increment(None, bits, a, 0, gates)
    return gates


def evaluate(gates, value):
    for controls, target in gates:
        if all((value >> control) & 1 for control in controls):
            value ^= 1 << target
    return value


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify():
    results = []
    total_odd_cases = 0
    for k in range(2, 8):
        constants = [c for c in range(3, 1 << k, 2) if prime(c)]
        if k >= 6:
            constants = sorted(set(constants[:3] + constants[-3:]))
        for c in constants:
            circuit = synthesize(k, c)
            counts = Counter(len(controls) for controls, _ in circuit)
            for p in range(1, 1 << k, 2):
                encoded = (p << k) | c
                product = evaluate(circuit, encoded)
                assert product == c * p, (k, c, p, product)
                assert evaluate(reversed(circuit), product) == encoded
                total_odd_cases += 1
            if k <= 3:
                for value in range(1 << (2 * k)):
                    assert evaluate(reversed(circuit), evaluate(circuit, value)) == value
            results.append({"k": k, "c": c, "gates": len(circuit),
                            "not": counts[0], "cnot": counts[1], "toffoli": counts[2]})
    return {"status": "passed", "odd_input_cases": total_odd_cases,
            "constant_rows": len(results), "rows": results}


if __name__ == "__main__":
    import json
    print(json.dumps(verify(), indent=2))
