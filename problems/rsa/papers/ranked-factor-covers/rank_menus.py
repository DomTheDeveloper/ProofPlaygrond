"""Finite rational menus for the semiprime strip 4/3 <= p/q <= 3/2."""
import argparse
from dataclasses import asdict
from fractions import Fraction
import json
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from rank_controls import next_prime, primes_upto
from rank_search import Stage, evaluate, merge, open_engine


LEFT, RIGHT = Fraction(4, 3), Fraction(3, 2)


class MenuFamily:
    def __init__(self, bits, budget):
        if bits < 1 or budget < 2 or budget & (budget - 1):
            raise ValueError("need a positive bit width and a power-of-two budget >= 2")
        self.bits = bits
        self.budget = budget
        # Least integer Y with 400Y² >= 441 * 2^(bits-1).
        self.y = 1 + isqrt((441 * (1 << (bits - 1)) - 1) // 400)
        self.radii = tuple(budget * budget // i for i in range(2, budget + 1))
        self.span = sum(self.radii)
        self.count = (self.y - 1) // (6 * self.span) + 1

    def address_of_ratio(self, rho):
        """Inverse construction, given the hidden ratio as separate data."""
        if not LEFT <= rho <= RIGHT:
            raise ValueError("ratio outside the menu strip")
        return min(self.count - 1, (self.y * (rho - LEFT)) // self.span)

    def rates(self, address):
        if not (0 <= address < self.count):
            raise ValueError(f"address must be in [0, {self.count})")
        covered = address * self.span
        for radius in self.radii:
            left = min(RIGHT, LEFT + Fraction(covered, self.y))
            covered += radius
            right = min(RIGHT, LEFT + Fraction(covered, self.y))
            yield left, right, radius

    def reverse(self, p, q):
        """Compute an address using given factors, for the reverse implication."""
        if not (2 <= q <= p and q <= self.y and (p*q).bit_length() == self.bits):
            raise ValueError("factors outside the requested width or size range")
        return self.address_of_ratio(Fraction(p, q))

    def rectangle(self, n, address):
        """Compile only the supplied address, using N and public parameters."""
        if n < 4 or n.bit_length() != self.bits:
            raise ValueError("input does not have the requested width")
        upper = isqrt(n)
        intervals = [(1, min(upper, 1 + self.budget**2))]
        for rate, _, radius in self.rates(address):
            c = isqrt(n * rate.denominator // rate.numerator)
            intervals.append((max(1, c - radius), min(upper, c + radius)))
        components = merge(intervals)
        length = sum(hi - lo + 1 for lo, hi in components)
        width = 1 + isqrt(length - 1)
        tiles = [((lo - 1) // width, (hi - 1) // width) for lo, hi in intervals]
        raw_blocks = sum(hi - lo + 1 for lo, hi in tiles)
        starts = [min(1 + j * width, upper + 1 - width)
                  for lo, hi in merge(tiles) for j in range(lo, hi + 1)]
        stage = Stage(self.budget, width, self.budget, raw_blocks, len(components),
                      length, len(starts), width * len(starts))
        return stage, starts

    def decode(self, n, address, engine):
        stage, starts = self.rectangle(n, address)
        with TemporaryDirectory(prefix="rank-menu-") as folder:
            factors = evaluate(n, stage, starts, engine, Path(folder))
        return {"n": n, "budget": self.budget, "menu_count": self.count,
                "address": address, "factors": factors, "stage": asdict(stage)}


def verify(max_bits, engine):
    if not 3 <= max_bits <= 24:
        raise ValueError("finite control width must be between 3 and 24 bits")
    budgets = (2, 4, 8)
    families = {(k, b): MenuFamily(k, b) for k in range(3, max_bits + 1) for b in budgets}
    for k in (*range(1, max_bits + 1), 127, 128, 2047, 2048, 4095, 4096, 8192):
        y = MenuFamily(k, 2).y
        target = 441 * (1 << (k - 1))
        assert (20*(y-1))**2 < target <= (20*y)**2
    for family in families.values():
        assert family.address_of_ratio(LEFT) == 0
        assert family.address_of_ratio(RIGHT) == family.count - 1
        for address in range(family.count):
            segments = list(family.rates(address))
            assert segments[0][0] == min(RIGHT, LEFT + Fraction(address * family.span, family.y))
            assert segments[-1][1] == min(RIGHT, LEFT + Fraction((address+1) * family.span, family.y))
            assert all(segments[i][1] == segments[i+1][0] for i in range(len(segments)-1))
            assert family.address_of_ratio(segments[0][0]) == address
        for invalid in (-1, family.count):
            try:
                list(family.rates(invalid))
            except ValueError:
                pass
            else:
                raise AssertionError("invalid address accepted")

    maximum_q = families[max_bits, 2].y
    primes = primes_upto(3*maximum_q//2)
    representatives = set()
    total = checks = native = 0
    by_width = {}
    wrong_address = None
    for q in primes:
        if q > maximum_q:
            break
        for p in primes:
            if 3*p < 4*q:
                continue
            if 2*p > 3*q:
                break
            n = p*q
            k = n.bit_length()
            if k > max_bits or q > families[k, 2].y:
                continue
            total += 1
            by_width[k] = by_width.get(k, 0) + 1
            for b in budgets:
                family = families[k, b]
                address = family.reverse(p, q)
                witnesses = [(left, radius) for left, right, radius in family.rates(address)
                             if left <= Fraction(p, q) <= right]
                assert witnesses
                for left, radius in witnesses:
                    c = isqrt(n * left.denominator // left.numerator)
                    assert q <= c <= q + radius
                stage, starts = family.rectangle(n, address)
                assert any(s <= q < s + stage.width for s in starts)
                checks += 1
                key = (k, b, address)
                if key not in representatives:
                    representatives.add(key)
                    assert family.decode(n, address, engine)["factors"] == (p, q)
                    native += 1
                if wrong_address is None and b == 2 and family.count > 1:
                    alternate = (address + family.count//2) % family.count
                    alt, columns = family.rectangle(n, alternate)
                    if all(gcd(n, s+r) == 1 for s in columns for r in range(alt.width)):
                        result = family.decode(n, alternate, engine)
                        assert result["factors"] is None
                        wrong_address = {"n": n, "p": p, "q": q, "budget": b,
                                         "successful_address": address, "missing_address": alternate}
    # Public synthetic case with a large address: factors generate the reverse witness only.
    table = primes_upto(66000)
    q = next_prime(isqrt(1 << 63) + 12345, table)
    p = next_prime(7*q//5, table)
    n = p*q
    family = MenuFamily(n.bit_length(), 4)
    address = family.reverse(p, q)
    example = family.decode(n, address, engine)
    assert example["factors"] == (p, q)
    return {"max_bits": max_bits, "budgets": budgets, "semiprimes": total,
            "by_width": by_width, "algebraic_checks": checks,
            "native_distinct_width_budget_address_checks": native,
            "wrong_address_miss": wrong_address, "synthetic_64_bit": example}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    decode = commands.add_parser("decode", help="test the supplied address at one stage")
    decode.add_argument("n", type=int)
    decode.add_argument("budget", type=int)
    decode.add_argument("address", type=int)
    decode.add_argument("--engine", type=Path)
    reverse = commands.add_parser("reverse", help="derive an address from known p and q")
    reverse.add_argument("p", type=int)
    reverse.add_argument("q", type=int)
    reverse.add_argument("budget", type=int)
    check = commands.add_parser("verify", help="exhaust small-width products and check native samples")
    check.add_argument("--max-bits", type=int, default=20)
    check.add_argument("--engine", type=Path)
    args = parser.parse_args()
    if args.mode == "reverse":
        family = MenuFamily((args.p * args.q).bit_length(), args.budget)
        out = {"menu_count": family.count, "address": family.reverse(args.p, args.q)}
    else:
        with open_engine(args.engine) as engine:
            if args.mode == "decode":
                out = MenuFamily(args.n.bit_length(), args.budget).decode(args.n, args.address, engine)
            else:
                out = verify(args.max_bits, engine)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
