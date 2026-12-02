"""Replay bounded polynomial checks and supplied-factor structural audits.

This verifier accepts no recovery target and performs no factor search.
The known factors are read explicitly from the archived generation answers.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1] / "artifacts" / "research-record"
INPUTS = ARCHIVE / "round_xiii" / "generated_inputs"

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    record = json.loads((HERE / "polynomial_validation_results.json").read_text())
    finite = record["finite_identity_check"]
    images_expected = {r["modulus"]: r for r in record["finite_evaluation_map"]["rows"]}
    require([r["modulus"] for r in finite["rows"]] == [9,15,21,25,35], "Finite domain changed")
    total_cases = total_comparisons = 0
    for row in finite["rows"]:
        m = row["modulus"]
        h = (m+1)//2
        images = Counter()
        count = 0
        for a0 in range(m):
            for a1 in range(m):
                for a2 in range(m):
                    u2 = a2*h % m
                    actual = ((2*u2+a1+a0)%m, (8*u2+2*a1+a0)%m,
                              (64*u2+8*a1+2*a0)*h%m)
                    expected = ((a0+a1+a2)%m, (a0+2*a1+4*a2)%m,
                                (a0+4*a1+16*a2)%m)
                    require(actual == expected, "Polynomial identity mismatch")
                    images[expected] += 1
                    count += 1
        require(count == row["coefficient_triples"], "Finite count mismatch")
        require(3*count == row["output_comparisons"], "Output count mismatch")
        expected_map = images_expected[m]
        require(len(images) == expected_map["distinct_output_triples"], "Image count mismatch")
        require(images[(0,0,0)] == expected_map["kernel_size"], "Kernel count mismatch")
        require(set(images.values()) == {expected_map["preimages_per_output"]}, "Fiber count mismatch")
        witness = expected_map["nonzero_kernel_witness"]
        if witness is not None:
            a,b,c = witness
            require(any(witness), "Kernel witness is zero")
            require(((a+b+c)%m, (a+2*b+4*c)%m, (a+4*b+16*c)%m) == (0,0,0), "Bad kernel witness")
        total_cases += count
        total_comparisons += 3*count
    require(total_cases == finite["total_coefficient_triples"] == 71865, "Total case mismatch")
    require(total_comparisons == finite["total_output_comparisons"] == 215595, "Total output mismatch")

    grid = record["existing_input_grid_audit"]
    hashes = grid["input_sha256"]
    for filename, expected in hashes.items():
        require(digest(INPUTS / filename) == expected, "Input hash mismatch: "+filename)
    public = {r["id"]: int(r["N"]) for r in json.loads((INPUTS/"public_products.json").read_text())["cases"]}
    answers = {r["id"]: r for r in json.loads((INPUTS/"generator_answers.json").read_text())["cases"]}
    require(len(public) == len(answers) == len(grid["rows"]) == 5, "Input count mismatch")
    steps = 0
    for row in grid["rows"]:
        ident = row["id"]
        p,q = int(answers[ident]["p"]), int(answers[ident]["q"])
        N = public[ident]
        require(p*q == N and p != q, "Generator identity mismatch")
        require(N.bit_length() == row["product_bits"] == 1024, "Product width mismatch")
        require([p.bit_length(),q.bit_length()] == row["factor_bits"] == [512,512], "Factor width mismatch")
        for index, factor in enumerate((p,q)):
            value = 1
            seen = {1}
            returns = []
            for exponent in range(1,2048):
                value = 2*value % factor
                seen.add(value)
                if value == 1:
                    returns.append(exponent)
                steps += 1
            require(len(seen) == row["distinct_grid_points_mod_each_factor"][index] == 2048, "Distinct-point mismatch")
            require(len(returns) == row["returns_to_one_in_test_interval"][index] == 0, "Unexpected period")
            require((returns[0] if returns else None) == row["earliest_return_in_test_interval"][index], "Return record mismatch")
        valuations = [((x-1) & -(x-1)).bit_length()-1 for x in (p,q)]
        require(1 << min(valuations) == row["previous_maximum_power_of_two_root_contract_length"], "Root capacity mismatch")
    require(steps == grid["modular_doubling_steps_total"] == 20470, "Grid operation count mismatch")
    print(json.dumps({
        "status":"all recorded bounded checks reproduced",
        "coefficient_triples":total_cases,
        "output_comparisons":total_comparisons,
        "image_and_kernel_counts_verified":5,
        "existing_products_verified":5,
        "geometric_grid_points_per_prime_factor":2048,
        "modular_doubling_steps":steps,
        "primality_basis":"recorded generation only; no new certificates",
        "factor_recovery_status":"not_run",
        "timings_reproduced":False,
        "record_sha256":digest(HERE/"polynomial_validation_results.json"),
        "verifier_sha256":digest(Path(__file__))
    }, indent=2))

if __name__ == "__main__":
    main()
