"""Run the fixed, public-input descent workloads and emit exact receipts as JSON."""
import argparse
import json
from pathlib import Path

from descent import experiment


HERE = Path(__file__).resolve().parent


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["48", "56", "80", "104", "112", "2048"])
    parser.add_argument("--joined",action="store_true")
    parser.add_argument("--deep", action="store_true", help="use the larger joined-search schedule")
    parser.add_argument("--multiplier", type=int, default=1)
    parser.add_argument("--offset",action="store_true",
                        help="probe both +2 and -2 multiples of the preceding convergent")
    args = parser.parse_args()
    inputs = json.loads((HERE/"inputs.json").read_text())
    ns = {str(int(n).bit_length()): int(n) for n in inputs["controls"]}
    ns["2048"] = int(inputs["number15"])
    # Columns are the bound, initial targets, spacing, proposals per target,
    # and maximum number of further strictly decreasing cofactor edges.
    settings = {"48": (53,48,9,256,3), "56": (89,64,9,384,3),
                "80": (311,80,9,512,3), "104": (997,80,9,512,3),
                "112": (1373,80,9,512,3), "2048": (6500,12,37,4096,5)}
    if args.deep:
        settings.update({"104": (3001,160,13,2048,3), "112": (5003,160,13,2048,3),
                         "2048": (6500,24,43,16384,5)})
    joined = args.joined or args.deep or args.offset
    print(json.dumps(experiment(ns[args.case], *settings[args.case], multiplier=args.multiplier,
                                joined=joined, return_basis=joined,
                                offsets=(2,-2) if args.offset else ()),indent=2))
