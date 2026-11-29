"""Generate or independently recheck the six first-center primality certificates.

Requires PARI/GP on PATH. Running without arguments verifies the committed
certificate data against the factors in three-controls.json.
"""
import argparse
import json
from pathlib import Path
import subprocess

EVIDENCE = Path(__file__).resolve().parents[2] / "artifacts" / "tooth-midpoint"
CERTS = EVIDENCE / "prime-certificates.json"


def run_gp(commands):
    run = subprocess.run(
        ["gp", "-fq", "-s", "128M"],
        input=commands + "\nquit\n", text=True, capture_output=True, check=True,
    )
    lines = [s for s in run.stdout.splitlines() if s.startswith("RESULT=")]
    if len(lines) != 1:
        raise RuntimeError("PARI failed to return one result: " + run.stderr[-1500:])
    return lines[0].removeprefix("RESULT=")


def gp_vector(value):
    if type(value) is int:
        return str(value)
    if not isinstance(value, list):
        raise ValueError("A PARI ECPP certificate contains only vectors and integers")
    return "[" + ",".join(gp_vector(v) for v in value) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    generate = parser.parse_args().generate
    controls = json.loads((EVIDENCE / "three-controls.json").read_text())
    factors = {case["suffix"] + "-" + side: int(case[side])
               for case in controls for side in ("p", "q")}
    certificates = {} if generate else json.loads(CERTS.read_text())
    if not generate and set(factors) != set(certificates):
        raise ValueError("Certificate labels disagree with the control inputs")
    for label, n in factors.items():
        if generate:
            result = run_gp(f'n={n}; c=primecert(n); print("RESULT=",c);')
            certificates[label] = json.loads(result)
        cert = certificates[label]
        if not isinstance(cert, list) or not cert or cert[0][0] != n:
            raise ValueError("Wrong subject for " + label)
        result = run_gp(f'c={gp_vector(cert)}; print("RESULT=",primecertisvalid(c));')
        if result != "1":
            raise ValueError("Invalid certificate for " + label)
        print(f"{label}: {n.bit_length()} bits, {len(cert)} verified ECPP links")
    if generate:
        CERTS.write_text(json.dumps(certificates, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
