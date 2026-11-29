"""Repeat the bounded RSA-280 trials on the published challenge integer."""
import json
from math import gcd, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from sympy import sieve
from sympy.ntheory import ecm

ROOT = Path(__file__).resolve().parent


def greatest_prime_power(p, bound):
    power = p
    while power <= bound // p:
        power *= p
    return power


def factorial_exponent(bound):
    level = [greatest_prime_power(p, bound) for p in sieve.primerange(2, bound + 1)]
    while len(level) > 1:
        level = [prod(level[i:i + 2]) for i in range(0, len(level), 2)]
    return level[0]


def run():
    number = int((ROOT / "modulus.txt").read_text())
    assert number.bit_length() == 928
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "multiplied-fermat"
        subprocess.run(["g++", "-O3", str(ROOT / "multiplied_fermat.cpp"),
                        "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        def fermat(n, count, width):
            return subprocess.check_output([exe, str(count), str(width)],
                                           input=str(n), text=True).strip()
        assert fermat(10403, 1, 16).startswith("factor 103 quotient 101 ")
        outcome = fermat(number, 2**20, 256)
    exponent = factorial_exponent(10**6)
    residue = pow(2, exponent, number)
    try:
        factors = sorted(map(int, ecm(number, B1=5000, B2=50000, max_curve=64, seed=280)))
    except ValueError as error:
        if str(error) != "Increase the bounds":
            raise
        factors = []
    if factors:
        assert prod(factors) == number
    print(json.dumps({"fermat": outcome, "bound": 10**6, "exponent_bits": exponent.bit_length(),
                      "pow2_mod_N": str(residue), "gcd": gcd(residue - 1, number),
                      "ECM": {"B1":5000,"B2":50000,"seed":280,"curve_budget":64,
                              "factors_returned":factors}}, indent=2))


if __name__ == "__main__":
    run()
