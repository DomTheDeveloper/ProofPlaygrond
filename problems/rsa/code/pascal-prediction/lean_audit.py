"""Check immutable source groups with AXLE and require named kernel receipts.

Command line: python lean_audit.py COMMIT interval|coding|paper
In a Pyodide console: await check(COMMIT, GROUP)
The normal local build uses the project's Lake target. This script is for a
targeted, reproducible HTTP check when that toolchain is unavailable.
"""
import asyncio
import base64
import hashlib
import json
import re
import sys
from urllib.request import Request, urlopen

GROUPS = {
    "interval": (("Challenge", "Arithmetic", "Words", "Midpoints", "Wide"),
                 ("Challenge.product_certificate", "Words.wrong_word",
                  "Midpoints.no_square", "Wide.gap_of_cover", "Wide.cuts_of_midpoint")),
    "coding": (("Coding", "Finite", "Threshold"),
               ("Coding.signed_menu", "Coding.recover_two_roots", "Finite.minimum_wrong_menu",
                "Threshold.ninety_seven_cannot_meet_promise")),
    "paper": (("Paper", "Interpolation", "Connections"),
              ("Interpolation.seed_root_count", "Paper.multiplicityVanishing_proof",
               "Paper.weightSubstitution_proof", "Paper.naturalBitEquivalences_proof")),
}
API = "https://api.github.com/repos/DomTheDeveloper/math/contents/problems/rsa/lean/pascal-prediction/PascalPrediction/"
AXLE = "https://axle.axiommath.ai/api/v1/check"


async def request(url, payload=None):
    headers = {"Accept": "application/json"}
    body = None if payload is None else json.dumps(payload).encode()
    if body is not None:
        headers["Content-Type"] = "application/json"
    if sys.platform == "emscripten":
        from pyodide.http import pyfetch
        response = await pyfetch(url, method="GET" if body is None else "POST",
                                 headers=headers, body=None if body is None else body.decode())
        if response.status != 200:
            raise RuntimeError(f"HTTP {response.status} from {url}")
        return await response.json()

    def fetch():
        with urlopen(Request(url, data=body, headers=headers), timeout=150) as response:
            return json.load(response)

    return await asyncio.to_thread(fetch)


async def check(commit, group):
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("enter a full immutable Git commit")
    names, terminals = GROUPS[group]

    async def load(name):
        response = await request(f"{API}{name}.lean?ref={commit}")
        data = base64.b64decode(response["content"])
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
        if blob != response["sha"]:
            raise ValueError(f"Git blob mismatch for {name}")
        text = data.decode("utf-8")
        if "import " not in text or "theorem " not in text or len(text.splitlines()) < 20:
            raise ValueError(f"empty or incomplete source for {name}")
        return name, text, blob

    sources = await asyncio.gather(*(load(name) for name in names))
    lines = ["import Mathlib"]
    offsets, blobs = {}, {}
    for name, text, blob in sources:
        # Blanking imports preserves all other source lines for diagnostic mapping.
        offsets[name] = len(lines) + 1
        blobs[name] = blob
        lines.extend("" if line.startswith("import ") else line for line in text.splitlines())
    sha = hashlib.sha256(chr(10).join(lines).encode()).hexdigest()
    sentinel = "PascalPrediction.Audit_" + sha[:16]
    lines.extend((f"theorem {sentinel} : True := True.intro", f"#print axioms {sentinel}"))
    lines.extend("#print axioms PascalPrediction." + t for t in terminals)
    source = chr(10).join(lines) + chr(10)
    if len(lines) < 100 or len(set(offsets.values())) != len(offsets):
        raise ArithmeticError("invalid combined source")
    response = await request(AXLE, {"content": source, "environment": "lean-4.35.0",
                                    "ignore_imports": False, "timeout_seconds": 120})
    messages = response.get("lean_messages", {})
    infos = messages.get("infos", [])
    printed = chr(10).join(str(v) for v in infos)
    required = [sentinel] + ["PascalPrediction." + t for t in terminals]
    missing = [name for name in required if name not in printed]
    errors = messages.get("errors", [])
    failures = response.get("failed_declarations")
    good = (response.get("okay") is True and failures == [] and not errors
            and not missing and "sorryAx" not in printed)
    report = {"commit": commit, "group": group, "source_lines": len(lines),
              "source_sha256_before_sentinel": sha, "blobs": blobs, "offsets": offsets,
              "okay": response.get("okay"), "passed": good, "missing_receipts": missing,
              "failed_declarations": failures, "errors": errors, "infos": infos}
    print(json.dumps(report, ensure_ascii=False))
    return report


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[2] not in GROUPS:
        raise SystemExit("usage: python lean_audit.py COMMIT interval|coding|paper")
    if not asyncio.run(check(sys.argv[1], sys.argv[2]))["passed"]:
        raise SystemExit(1)
