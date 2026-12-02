"""Generate five synthetic RSA products and label generator-known answers.

This program performs key generation and arithmetic consistency checks only.
It contains no factor-recovery routine and accepts no target modulus.
"""

import hashlib
import json
from pathlib import Path
from time import perf_counter

import cryptography
from cryptography.hazmat.primitives.asymmetric import rsa


def main():
    destination = Path(__file__).resolve().parent
    public_cases = []
    known_answers = []
    generation_seconds = []
    verification_seconds = []
    observed = set()

    for index in range(1, 6):
        started = perf_counter()
        private = rsa.generate_private_key(
            public_exponent=65537, key_size=1024
        ).private_numbers()
        generation_seconds.append(perf_counter() - started)

        started = perf_counter()
        p, q = sorted((private.p, private.q))
        n = private.public_numbers.n
        assert p != q
        assert p.bit_length() == q.bit_length() == 512
        assert n.bit_length() == 1024
        assert p * q == n
        assert n not in observed
        observed.add(n)
        verification_seconds.append(perf_counter() - started)

        case_id = f"generated-1024-{index:02d}"
        public_cases.append({"id": case_id, "N": str(n), "N_bits": 1024})
        known_answers.append({
            "id": case_id,
            "p": str(p),
            "q": str(q),
            "p_bits": 512,
            "q_bits": 512,
            "answer_origin": "returned by the key generator; not recovered from N",
        })

    files = {
        "public_products.json": {
            "description": "Five synthetic 1024-bit products; no factors in this file",
            "cases": public_cases,
        },
        "generator_answers.json": {
            "description": "Generator-known answers, not factor-recovery results",
            "cases": known_answers,
        },
    }
    digests = {}
    sizes = {}
    for name, content in files.items():
        data = (json.dumps(content, indent=2) + "\n").encode("utf-8")
        (destination / name).write_bytes(data)
        digests[name] = hashlib.sha256(data).hexdigest()
        sizes[name] = len(data)

    receipt = {
        "status": "five synthetic products generated; arithmetic checks passed",
        "generator": "cryptography.hazmat.primitives.asymmetric.rsa.generate_private_key",
        "cryptography_version": cryptography.__version__,
        "count": 5,
        "product_bits": 1024,
        "factor_bits": [512, 512],
        "distinct_products": True,
        "distinct_factors_within_each_product": True,
        "all_products_verified": True,
        "primality_basis": "standard library RSA key generation; no independent primality certificates produced",
        "generation_seconds_per_case": generation_seconds,
        "arithmetic_check_seconds_per_case": verification_seconds,
        "factor_recovery_status": "not_run",
        "factor_recovery_successes": None,
        "factor_recovery_failures": None,
        "factor_recovery_timeouts": None,
        "factor_recovery_runtime": None,
        "first_answer_recovery_cost": None,
        "amortized_recovery_cost": None,
        "recovery_cost_ledger": {
            key: None for key in (
                "T_build", "T_setup", "T_online", "T_verify", "S_index", "S_peak"
            )
        },
        "file_sha256": digests,
        "file_size_bytes": sizes,
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (destination / "generation_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "status": receipt["status"],
        "count": 5,
        "product_bits": 1024,
        "factor_recovery_status": "not_run",
        "files": list(files) + ["generation_receipt.json"],
    }))


if __name__ == "__main__":
    main()
