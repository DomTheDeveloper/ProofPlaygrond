"""Generate and decode public prime-power checkpoints of a signed torus projection."""
import argparse
import json
from math import isqrt
from random import Random, SystemRandom
from time import perf_counter

from batch_sieve import split_stream
from collision_sieve import compact
from signed_projection import sample_projection, window


def prime_power_blocks(bits, bound):
    """Two to the input bit length; largest odd prime powers at most bound."""
    if bound < 2:
        raise ValueError("bound must be at least two")
    blocks = [(2, bits)]
    for prime in range(3, bound + 1, 2):
        if any(prime % i == 0 for i in range(3, isqrt(prime) + 1, 2)):
            continue
        exponent, power = 1, prime
        while power <= bound // prime:
            power *= prime
            exponent += 1
        blocks.append((prime, exponent))
    return blocks


def checkpoint_residues(arithmetic, projected_point, blocks):
    """Return N-only residues and the final point. This stage performs no gcd."""
    point = projected_point
    residues = [int(point[0]) - 1, int(point[1])]
    squarings, products, used = 0, 0, 0
    for prime, exponent in blocks:
        if prime == 2:
            for _ in range(exponent):
                point = arithmetic.square(point)
            squarings += exponent
        else:
            power = prime**exponent
            point = arithmetic.power(point, power)
            # Torus.power starts at identity and scans every bit.
            squarings += power.bit_length()
            products += power.bit_count()
        used += 1
        residues.extend((int(point[0]) - 1, int(point[1])))
        if point == (1, 0):
            break
    return point, residues, dict(blocks_used=used, extra_torus_squarings=squarings,
                                 extra_torus_products=products, residues=len(residues))


def prepare(n, d, rng, blocks):
    projection, info = sample_projection(n, d, rng)
    if projection is None:
        return None, dict(status="factored", source=info["source"], factors=info["factors"])
    arithmetic, point = projection
    final, residues, costs = checkpoint_residues(arithmetic, point, blocks)
    decoded = split_stream(n, residues)
    costs.update(setup_draws=info["draw_count"], decoder_gcds=decoded["gcd_calls"],
                 global_identity=(final == (1, 0)))
    if decoded["factors"]:
        return None, dict(status="factored", source="checkpoint",
                          factors=decoded["factors"], witness=decoded["witness"], **costs)
    if final == (1, 0):
        raise ArithmeticError("global identity without a separating checkpoint")
    return (arithmetic, final), costs


def recover_smooth(n, max_width, d=None, seed=None, smooth_bound=31, shots=4):
    """Random D per shot, or one shared projected point when d is fixed.

    The input promise is N=pq for distinct odd primes. Without it the original
    projection sampler can reject indefinitely.
    """
    if n < 15 or n % 2 == 0 or isqrt(n)**2 == n:
        raise ValueError("expected a product of distinct odd primes")
    if max_width < 1 or shots < 1:
        raise ValueError("width and shot budgets must be positive")
    blocks = prime_power_blocks(n.bit_length(), smooth_bound)
    clock = perf_counter()
    root = isqrt(n+1)
    if root*root == n+1:
        return dict(status="factored", source="twin", factors=[root-1, root+1],
                    widths=[], setups=[], seconds=perf_counter()-clock)
    rng = SystemRandom() if seed is None else Random(seed)
    fixed, widths, setups = None, [], []
    width = 1
    while True:
        widths.append(width)
        for _ in range(shots if d is None else 1):
            prepared = fixed
            if prepared is None:
                trial_d = rng.randrange(1, n) if d is None else d
                prepared, info = prepare(n, trial_d, rng, blocks)
                if prepared is None:
                    return dict(**info, widths=widths, setups=setups, seconds=perf_counter()-clock)
                setups.append(info)
                if d is not None:
                    fixed = prepared
            arithmetic, point = prepared
            hit = window(n, arithmetic, point, width)
            if hit:
                return dict(**hit, widths=widths, setups=setups, seconds=perf_counter()-clock)
        if width == max_width:
            return dict(status="bounded_miss", widths=widths, setups=setups,
                        seconds=perf_counter()-clock)
        width = min(max_width, 2*width)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=lambda value: int(value, 0))
    parser.add_argument("--cap", type=int, required=True)
    parser.add_argument("--D", type=int)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--bound", type=int, default=31)
    args = parser.parse_args()
    print(json.dumps(compact(recover_smooth(args.N, args.cap, args.D, args.seed, args.bound)), indent=2))
