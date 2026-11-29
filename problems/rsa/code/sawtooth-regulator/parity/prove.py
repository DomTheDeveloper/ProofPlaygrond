"""Generate portable PARI primality certificates for the comparison factors or tooth-tip primes."""
import argparse
import json
from pathlib import Path

from cypari import pari

HERE = Path(__file__).resolve().parent

def certify(label, numbers):
    pari.allocatemem(128 << 20, 1 << 30, silent=True)
    proofs = {}
    for key, p in numbers.items():
        proof = pari(p).primecert()
        assert int(proof.primecertisvalid()) == 1
        chain = json.loads(str(proof))
        assert (chain if isinstance(chain, int) else chain[0][0]) == p
        proofs[key] = chain
    path = HERE / "certificates" / (label + ".json")
    path.write_text(json.dumps(proofs, separators=(",", ":")) + "\n")
    print("Certified", label, flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label")
    label = parser.parse_args().label
    if label == "tips":
        numbers = json.loads((HERE / "tips.json").read_text())["primes"]
    else:
        row = json.loads((HERE / ("case-" + label + ".json")).read_text())
        numbers = {k: row[k] for k in ("p", "q")}
    certify(label, numbers)
