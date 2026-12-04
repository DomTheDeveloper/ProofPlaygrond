"""Place next to signed_projection.py and orbit_controls.json, then run with Python."""
import hashlib
import json
import platform
import sys
from math import gcd
from pathlib import Path
from random import Random

import flint

CAP = 256
WIDTHS = [1 << k for k in range(CAP.bit_length())]


def verify_bounded_miss(n, factors, arithmetic, point):
    """Check every scalar difference at every width by CRT, without a quadratic loop."""
    p, q = factors
    if not 1 < p < q or p*q != n or gcd(p, q) != 1:
        raise ValueError("invalid factor labels")
    candidates = 0
    for width in WIDTHS:
        marks = arithmetic.marks(point, width)
        for values in zip(*marks):
            pairs = {(value % p, value % q) for value in values}
            # Equal coordinate mod p iff equal coordinate mod q, for every mark pair.
            # Each projection is injective on distinct pairs iff its cardinality agrees.
            if len({a for a, _ in pairs}) != len(pairs) or len({b for _, b in pairs}) != len(pairs):
                raise ValueError("a coordinate difference has a proper gcd")
            candidates += len(values)*(len(values)-1)//2
    return candidates


def main():
    bundle = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent
    sys.path.insert(0, str(bundle))
    from signed_projection import recover, sample_projection

    source = (bundle / "orbit_controls.json").read_bytes()
    rows = []
    for record in json.loads(source):
        n = int(record["N"], 16)
        bits = n.bit_length()
        if bits > 8192:
            continue
        seed = 23746819 + bits  # Matches signed_fixtures.py.
        result = recover(n, D=-1, max_width=CAP, rng=Random(seed))
        # Factor labels are first accessed after the N-only solver has returned.
        factors = tuple(sorted(int(value, 16) for value in record["labels"]))
        row = {
            "bits": bits, "rep": record["rep"], "N_hex": hex(n), "seed": seed,
            "widths_tried": [item["width"] for item in result["rounds"]],
            "status": result["status"], "seconds": round(result["seconds"], 6)
        }
        if result["status"] == "factored":
            p, q = sorted(result["factors"])
            if (p, q) != factors or not 1 < p < q or p*q != n:
                raise ValueError("invalid recovered factors")
            row.update(factors_hex=[hex(p), hex(q)], verification="factor product and labels")
        else:
            if result["status"] != "bounded_miss" or row["widths_tried"] != WIDTHS:
                raise ValueError("unexpected terminal state")
            projection, details = sample_projection(n, -1, Random(seed))
            if projection is None:
                raise ValueError("setup replay returned an immediate factor")
            arithmetic, point = projection
            count = verify_bounded_miss(n, factors, arithmetic, point)
            row.update(
                setup_draws=details["draw_count"],
                coordinate_differences_verified=count,
                verification="coordinate equality partitions modulo both labeled primes"
            )
        rows.append(row)
    print(json.dumps({
        "input_selection": "orbit_controls.json, all rows with bit length at most 8192",
        "input_file_sha256": hashlib.sha256(source).hexdigest(),
        "method": "N-only fixed D=-1, one projected point reused across dyadic widths",
        "width_cap": CAP, "seed_formula": "23746819 + bit_length(N)",
        "python": platform.python_version(), "python_flint": flint.__version__, "rows": rows
    }, indent=2))


if __name__ == "__main__":
    main()
