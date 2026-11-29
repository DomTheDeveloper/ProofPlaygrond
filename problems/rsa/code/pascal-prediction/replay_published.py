"""Replay the public arithmetic witnesses at one immutable Git revision.

Run with Python 3.10+ as 'python replay_published.py COMMIT'. In a browser
running Pyodide, await verify(COMMIT). Both use Python's standard library.
"""
import asyncio
import base64
import hashlib
import importlib
import json
from pathlib import Path
import re
import sys
import tempfile
from urllib.request import urlopen

API = "https://api.github.com/repos/DomTheDeveloper/math/contents/problems/rsa/"
CODE = ("fieldcode.py", "rsa280.py", "trillion_midpoints.py", "modular_certificate.py",
        "grid_census.py")
DATA = ("rsa280.json", "trillion-midpoints.json", "modular-sieve.json", "grid-census.json")


async def read_blob(path, commit):
    url = f"{API}{path}?ref={commit}"
    if sys.platform == "emscripten":
        from pyodide.http import pyfetch
        response = await pyfetch(url)
        if response.status != 200:
            raise RuntimeError(f"HTTP {response.status}: {path}")
        value = await response.json()
    else:
        def read():
            with urlopen(url, timeout=90) as response:
                return json.load(response)
        value = await asyncio.to_thread(read)
    content = base64.b64decode(value["content"])
    header = b"blob " + str(len(content)).encode() + bytes([0])
    if hashlib.sha1(header + content).hexdigest() != value["sha"]:
        raise ArithmeticError(f"Git blob mismatch for {path}")
    return content


async def verify(commit):
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("a full Git commit is required")
    paths = [f"code/pascal-prediction/{name}" for name in CODE]
    paths += [f"witness/pascal-prediction/{name}" for name in DATA]
    blobs = await asyncio.gather(*(read_blob(path, commit) for path in paths))
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        for path, content in zip(paths, blobs):
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        code = str(root / "code/pascal-prediction")
        sys.path.insert(0, code)
        modules = [Path(filename).stem for filename in CODE]
        original = {name: sys.modules.pop(name) for name in modules if name in sys.modules}
        try:
            rsa, wide, small, grids = [importlib.import_module(name) for name in modules[1:]]
            actual = [rsa.compute(), wide.calculate(), small.certificate(), grids.census()]
        finally:
            sys.path.remove(code)
            for name in modules:
                sys.modules.pop(name, None)
            sys.modules.update(original)
    expected = [json.loads(data) for data in blobs[len(CODE):]]
    checks = {name: result == target for name, result, target in zip(DATA, actual, expected)}
    summary = {"commit": commit, "checks": checks, "gap_bits": actual[1]["gap_bits"],
               "midpoints": actual[1]["progression_certificate"]["width"],
               "survivors": actual[1]["progression_certificate"]["remaining"],
               "million_mask_intersection": actual[2]["intersection"],
               "grid_low_bit_histogram": actual[3]["offsets"][1]["size_histogram"][:4]}
    print(json.dumps(summary, sort_keys=True))
    if not all(checks.values()):
        raise ArithmeticError("witness mismatch: " + ", ".join(k for k, v in checks.items() if not v))
    return summary


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python replay_published.py COMMIT")
    asyncio.run(verify(sys.argv[1]))
