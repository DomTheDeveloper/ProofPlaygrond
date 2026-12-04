"""Generate public consecutive GMP probable-prime pairs and replay the N-only search."""
import argparse
from dataclasses import asdict
import json
from math import isqrt
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from rank_search import open_engine, search


GENERATOR = r"""
#include <gmpxx.h>
#include <iostream>
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    mpz_class lower(argv[1]), q, p;
    mpz_nextprime(q.get_mpz_t(), lower.get_mpz_t());
    mpz_nextprime(p.get_mpz_t(), q.get_mpz_t());
    std::cout << q << '\n' << p << '\n'
              << mpz_probab_prime_p(q.get_mpz_t(), 50) << '\n'
              << mpz_probab_prime_p(p.get_mpz_t(), 50) << '\n';
}
"""


def expired(signum, frame):
    raise TimeoutError("close-pair recovery exceeded its timeout")


def run(bits, generator, engine, timeout):
    x_squared = 1 << (bits - 1)
    start = 27 * 2**(bits//2 - 5)
    tic = perf_counter()
    output = subprocess.check_output([str(generator), str(start)], text=True, timeout=timeout)
    q, p, q_test, p_test = map(int, output.splitlines())
    generation_seconds = perf_counter() - tic
    n = p*q
    # X = sqrt(2^(bits-1)). Since log(2) > 2/3, this rational gap test implies p-q < 4 log X.
    if not (x_squared < start**2 and start < q < p and (4*p)**2 < 25*x_squared
            and 3*(p-q) <= 4*(bits-1) and n.bit_length() == bits
            and q_test > 0 and p_test > 0):
        raise AssertionError("fixture generation or probable-prime verification failed")
    tic = perf_counter()
    signal.alarm(timeout)
    try:
        pair, stages = search(n, engine)
    finally:
        signal.alarm(0)
    elapsed = perf_counter() - tic
    if pair is None or pair != (p, q) or pair[0]*pair[1] != n:
        raise AssertionError("recovery failed multiplication check")
    midpoint = 1 + isqrt(n - 1)
    difference = isqrt(midpoint*midpoint - n)
    if (midpoint-difference, midpoint+difference) != (q, p):
        raise AssertionError("first-midpoint Fermat check failed")
    return {"bits": bits, "x_squared": x_squared, "start": start, "n": n, "q": q, "p": p,
            "gap": p-q, "gmp_probable_prime_repetitions": 50,
            "gmp_q_status": q_test, "gmp_p_status": p_test,
            "primality": "probable primes", "generation_seconds": round(generation_seconds, 6),
            "factor_seconds": round(elapsed, 6), "verified_product": True,
            "first_fermat_midpoint_matches": True,
            "cumulative_dimensions": sum(s.width+s.columns for s in stages),
            "stages": [asdict(s) for s in stages]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--timeout", type=int, default=60, help="seconds per generation or search")
    parser.add_argument("--bits", type=int, nargs="+", choices=(512, 1024, 2048, 4096),
                        default=(512, 1024, 2048, 4096))
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("timeout must be positive")
    signal.signal(signal.SIGALRM, expired)
    with open_engine(args.engine) as engine, TemporaryDirectory(prefix="rank-close-") as folder:
        source = Path(folder) / "pair.cpp"
        generator = source.with_suffix("")
        source.write_text(GENERATOR)
        subprocess.run(["c++", "-std=c++17", "-O2", str(source), "-lgmpxx", "-lgmp",
                        "-o", str(generator)], check=True, timeout=args.timeout)
        print(json.dumps([run(bits, generator, engine, args.timeout) for bits in args.bits], indent=2))


if __name__ == "__main__":
    main()
