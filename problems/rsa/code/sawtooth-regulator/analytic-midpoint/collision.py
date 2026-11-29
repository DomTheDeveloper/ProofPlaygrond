"""Convert a coarse interval containing a positive regulator multiple to a narrow one."""

from fractions import Fraction
from math import ceil, floor, isqrt

from midpoint import Infrastructure, factor_from_multiple
from prime_window import enclose_product


def jump(infra, y):
    """Exact ideal arithmetic with outward distance bounds at each binary step."""
    target = y * infra.scale
    state = infra.first()
    for j in range(y.bit_length(), -1, -1):
        if j != y.bit_length():
            state = infra.square(state)
        state = infra.bracket(state, target >> j)
        if state.hi - state.lo > infra.scale // 16:
            raise ArithmeticError("unable to certify jump accuracy")
    return state


def center_out(last, mid):
    yield mid
    for offset in range(1, max(mid, last - mid) + 1):
        if mid + offset <= last:
            yield mid + offset
        if mid >= offset:
            yield mid - offset


def search_window(d, lo, hi, probe_order):
    """Return any verified period, or a miss if the window has no detected collision."""
    lo, hi = Fraction(lo), Fraction(hi)
    if not 0 < lo <= hi:
        raise ValueError("positive ordered interval required")
    left, right = floor(lo), ceil(hi)
    stride = isqrt(right - left) + 1
    last = (right - left + stride - 1) // stride
    lift = right + stride + 4
    infra = Infrastructure(d, lift.bit_length() + 2*d.bit_length().bit_length() + 72)
    scale = infra.scale
    babies = {}
    probes = 0

    def counts(how):
        return {"stride": stride, "baby_ideals": len(babies), "probes": probes,
                "method": how, "square_compositions": infra.squarings}

    def result(a, b, how):
        if a <= 0 or b - a > scale:
            raise ArithmeticError("collision did not give a positive width-one interval")
        return (Fraction(a, scale), Fraction(b, scale)), counts(how)

    state = infra.first()
    while state.lo <= (stride + 5) * scale:
        key = (state.p, state.q)
        if key in babies:
            if state.q != 1:
                raise ArithmeticError("principal cycle failed to close at identity")
            return result(state.lo, state.hi, "baby cycle")
        babies[key] = (state.lo, state.hi)
        state = infra.forward(state)
        if state.hi - state.lo > scale // 16:
            raise ArithmeticError("unable to certify baby distance")

    if probe_order == "geometric":
        # ln(hR) is the quantity being estimated. This changes search order only.
        guess = isqrt(floor(lo*hi))
        start_index = max(0, min(last, (guess - left - 3 + stride//2)//stride))
    elif probe_order == "arithmetic":
        start_index = last//2
    else:
        raise ValueError("unrecognized probe order")
    for j in center_out(last, start_index):
        # The first grid point after a true multiple is at least 2 beyond it
        # and less than stride+3 beyond it, even with integer endpoint rounding.
        probe = left + 3 + j*stride
        state = jump(infra, probe)
        probes += 1
        match = babies.get((state.p, state.q))
        if match is not None:
            a, b = state.lo - match[1], state.hi - match[0]
            if a > 0:
                return result(a, b, "matched ideals")
    return None, counts("no match")


def recover_multiple(d, lo, hi, *, probe_order="geometric"):
    """lo..hi contains kR for unknown k >= 1. No factor or regulator is input."""
    lo, hi = Fraction(lo), Fraction(hi)
    if probe_order != "adaptive":
        multiple, stats = search_window(d, lo, hi, probe_order)
        if multiple is None:
            raise ArithmeticError("no collision covered the promised interval")
        return multiple, stats
    estimate = isqrt(floor(lo*hi))
    radius = 16
    stages = []
    while True:
        low, high = max(lo, estimate-radius), min(hi, estimate+radius)
        multiple, stats = search_window(d, low, high, "geometric")
        stages.append(stats)
        if multiple is not None:
            total = {k: sum(s[k] for s in stages)
                     for k in ("probes", "baby_ideals", "square_compositions")}
            return multiple, {**stats, **total, "stages": len(stages),
                              "peak_baby_ideals": max(s["baby_ideals"] for s in stages)}
        if low == lo and high == hi:
            raise ArithmeticError("no collision covered the promised interval")
        radius *= 4


def solve(n, m, genus, x, *, probe_order="geometric"):
    """genus is a proved divisor of h. Use 1 when no divisibility is given."""
    if genus < 1:
        raise ValueError("positive class-number divisor required")
    raw, e = enclose_product(n*m, x)
    window = (Fraction(raw.lo)/genus, Fraction(raw.hi)/genus)
    multiple, stats = recover_multiple(n*m, *window, probe_order=probe_order)
    split = factor_from_multiple(n, *multiple, multiplier=m)
    if split and split.factors[0]*split.factors[1] != n:
        raise ArithmeticError("failed output check")
    return {"N": str(n), "m": m, "genus_divisor": genus, "X": x,
            "log_error": str(e), "coarse_T": list(map(str, raw)), "probe_order": probe_order,
            "multiple": list(map(str, multiple)), **stats,
            "factors": list(split.factors) if split else None}


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--multiplier", type=int, default=1)
    parser.add_argument("--genus", type=int, default=1)
    parser.add_argument("--cutoff", type=int, default=4096)
    args = parser.parse_args()
    print(json.dumps(solve(args.n, args.multiplier, args.genus, args.cutoff), indent=2))
