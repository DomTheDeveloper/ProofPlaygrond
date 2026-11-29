"""Translate complete unsuccessful valuation searches into exact exclusions on the larger prime."""
import json
from hashlib import sha256
from pathlib import Path

from dyadic_search import odd_root


def excluded_suffixes(n, runs):
    classes = set()
    witnesses = []
    for run in runs:
        if any(lane["squares"] for lane in run["lanes"]):
            raise ValueError("A square was reported in this search")
        u, v, j = (run[key] for key in ("u", "v", "j"))
        modulus = 1 << j
        value = v * n * pow(u, -1, modulus) % modulus
        if value % 8 != 1 or j < 3:
            raise ValueError("Expected four odd square roots")
        one = odd_root(value, j)
        period = modulus // 2
        residues = sorted({one % period, -one % period})
        assert len(residues) == 2
        for a in residues:
            assert all((u * x * x - v * n) % modulus == 0 for x in (a, a + period))
            classes.add((j - 1, a))
        witnesses.append(dict(u=u, v=v, valuation=j, bits=j - 1, residues=residues))

    # A shorter suffix can include one or more longer suffixes.
    disjoint = []
    for bits, a in sorted(classes):
        if not any(a % (1 << previous_bits) == b for previous_bits, b in disjoint):
            disjoint.append((bits, a))
    bits = max(s for s, _ in disjoint)
    residues = sorted({v for s, a in disjoint for v in range(a, 1 << bits, 1 << s)})
    assert len(residues) == sum(1 << (bits - s) for s, _ in disjoint)
    assert all(a % 2 == 1 for a in residues)
    return dict(bits=bits, excluded_count=len(residues), possible_odd_suffixes=1 << (bits - 1),
                residues=[str(a) for a in residues], witnesses=witnesses)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    n = int(json.loads((here / "number-15.json").read_text())["n"])
    ident = sha256(str(n).encode()).hexdigest()[:14]
    records = json.loads((here / "dyadic-results" / (ident + ".json")).read_text())
    result = excluded_suffixes(n, records["runs"])
    (here / "target-excluded-suffixes.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["excluded_count"], "excluded odd residues modulo 2^" + str(result["bits"]))
