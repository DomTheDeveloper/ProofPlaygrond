"""Cross-check the C portfolio against the audited Python reference.

For each input, the C binary (atlas_factor) and Python factor_portfolio.
factor_integer must agree on status and on the exact proper split. A semiprime
has a unique factorization, so whichever classical stage finds it, both must
return the same pair; primes and prime powers exercise the unknown/trial paths.
This proves the C port is equivalent to the reference on the tested inputs; it
is not a factoring benchmark and factors nothing of cryptographic size.
"""
import json
import subprocess
import sys
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from factor_portfolio import factor_integer  # noqa: E402

BINARY = HERE / "atlasfactor_gmp"


def c_factor(n, args=()):
    out = subprocess.check_output([str(BINARY), str(n), *map(str, args)], text=True)
    return json.loads(out)


# Semiprimes (factored by both), a prime cube (trial), and primes (both unknown).
BATTERY = [
    15, 91, 143, 10403, 47897,                 # small semiprimes
    211 * 10007, 257 * 65537, 1009 * 5003,      # unbalanced mid-range
    9973 * 99991, 65521 * 65537,                # bigger / balanced
    101 ** 3,                                   # prime cube -> (101, 10201)
    1000003, 1000000007, (1 << 61) - 1,         # primes -> unknown
]


def check():
    compared = factored = unknown = 0
    for n in BATTERY:
        c = c_factor(n)
        py = factor_integer(n)
        c_fac = tuple(c["factors"]) if c["factors"] else None
        py_fac = tuple(py["factors"]) if py["factors"] else None
        # The C split, if any, must independently verify.
        if c_fac is not None:
            assert len(c_fac) == 2 and 1 < c_fac[0] <= c_fac[1] < n and prod(c_fac) == n, (n, c_fac)
        # C and Python must agree on both status and the exact pair.
        assert c["status"] == py["status"], (n, "status", c["status"], py["status"])
        assert c_fac == py_fac, (n, "pair", c_fac, py_fac)
        compared += 1
        if c["status"] == "factored":
            factored += 1
        else:
            unknown += 1
    # Also confirm the new C stages fire on inputs tuned to them.
    lehman = c_factor(211 * 10007, ("--fermat", 0, "--pm1", 0, "--rho-steps", 0,
                                    "--lehman-mult", 400, "--lehman-sq", 200000))
    assert lehman["method"] == "lehman" and tuple(lehman["factors"]) == (211, 10007), lehman
    pp1 = c_factor(839 * 1000003, ("--fermat", 0, "--pm1", 0, "--rho-steps", 0, "--pp1", 64))
    assert pp1["method"] == "williams_pplus1" and tuple(pp1["factors"]) == (839, 1000003), pp1
    # ECM (no Python counterpart): verify it extracts a correct, exact split when
    # it succeeds. Factors are checked by multiplication; method must be "ecm".
    ecm_checks = 0
    for n, pair in ((211 * 10007, (211, 10007)), (709 * 1410437245416079, (709, 1410437245416079))):
        e = c_factor(n, ("--fermat", 0, "--pm1", 0, "--rho-steps", 0,
                         "--ecm-curves", 300, "--ecm-b1", 5000))
        assert e["status"] == "factored" and e["method"] == "ecm", (n, e)
        assert tuple(e["factors"]) == pair and prod(e["factors"]) == n, (n, e)
        ecm_checks += 1
    # Stage 2 (--ecm-b2 > --ecm-b1) must run and still return a verified split.
    e2 = c_factor(1000000007000000011, ("--fermat", 0, "--pm1", 0, "--rho-steps", 0,
                                        "--ecm-curves", 300, "--ecm-b1", 2000, "--ecm-b2", 50000))
    assert e2["status"] == "factored" and e2["method"] == "ecm", e2
    assert prod(e2["factors"]) == 1000000007000000011, e2
    ecm_checks += 1
    return {"status": "C and Python agree on every input",
            "compared": compared, "factored": factored, "unknown": unknown,
            "isolated_stage_checks": ["lehman", "williams_pplus1"],
            "ecm_correctness_checks": ecm_checks}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
