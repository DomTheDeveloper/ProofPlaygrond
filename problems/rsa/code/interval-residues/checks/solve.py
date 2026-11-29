"""Run the unsigned decoder. The only experiment inputs here are the products and hints."""
from pathlib import Path
import json
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from decoder import from_directions, recover

cases = json.loads((ROOT / "data/examples.json").read_text())
panels = json.loads((ROOT / "data/unsigned.json").read_text())
results = {}
for case in cases:
    key, N = str(case["label"]), int(case["N"])
    factors, info = recover(N, from_directions(N, panels[key]), errors=8)
    info["verified_divisors"] = factors
    if factors:
        assert all(N % p == 0 and 1 < p < N for p in factors)
    results[key] = info
    print(key, [s for s in (info.get("dimension"),info.get("M_bits"),info.get("guaranteed_agreement_bits"),bool(factors))], flush=True)
    (ROOT / "checks/decoded.json").write_text(json.dumps(results, indent=2) + "\n")
