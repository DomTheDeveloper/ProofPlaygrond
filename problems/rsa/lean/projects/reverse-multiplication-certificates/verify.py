#!/usr/bin/env python3
"""Fresh compilation and complete theorem audit. By Dom the Developer."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="Lean 4.35.0 executable")
    parser.add_argument("--mathlib", type=Path, required=True, help="Prepared Mathlib checkout")
    parser.add_argument("--timeout", type=int, default=300, help="Seconds per compiler invocation")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "verification",
                        help="Receipt and log directory; choose a new path to preserve an earlier run")
    parser.add_argument("--max-memory", type=int, default=2500,
                        help="Lean memory cap in MiB per compiler invocation")
    args = parser.parse_args()
    ml = args.mathlib.resolve()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.35.0," not in version or LEAN_COMMIT not in version:
        raise SystemExit("Unexpected compiler: " + version)
    if (ml / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise SystemExit("Mathlib toolchain mismatch")
    revision = subprocess.check_output(["git", "-C", str(ml), "rev-parse", "HEAD"], text=True).strip()
    if revision != MATHLIB_COMMIT:
        raise SystemExit("Prepared Mathlib checkout differs from the pinned revision")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if next(p["rev"] for p in packages if p["name"] == "mathlib") != MATHLIB_COMMIT:
        raise SystemExit("Unexpected manifest pin")
    modules = re.findall(r"(?m)^import ([\w.]+)$", (ROOT / "Certificates.lean").read_text())
    module_files = {path.stem for path in ROOT.glob("*.lean")} - {"Certificates", "Audit"}
    if len(modules) != len(set(modules)) or set(modules) != module_files:
        raise SystemExit("The aggregate must include every mathematical source exactly once")
    selected = re.search(r"let modules : Array String := #\[([^]]*)\]", (ROOT / "Audit.lean").read_text())
    if not selected or set(re.findall(r'"([\w.]+)"', selected.group(1))) != set(modules):
        raise SystemExit("Aggregate and axiom-audit module sets differ")
    sources = [ROOT.parent / "reverse-route-speed/AffineScan.lean",
               ROOT.parents[2] / "main/known-n-reversibility/lean/KnownNReversibility.lean"]
    sources += [ROOT / (m + ".lean") for m in modules + ["Certificates", "Audit"]]
    libraries = [ml / ".lake/build/lib/lean"]
    for parent in [ml / ".lake/packages", ml.parent]:
        if parent.is_dir():
            libraries += [p / ".lake/build/lib/lean" for p in parent.iterdir()
                          if (p / ".lake/build/lib/lean").is_dir()]
    output_dir = args.output_dir.resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "receipt.json").unlink(missing_ok=True)
    transcript = [version, "Mathlib revision: " + revision,
                  f"Compiler cap: {args.max_memory} MiB; minimum reserve: 512 MiB", ""]
    timings = {}
    with tempfile.TemporaryDirectory(prefix="rsa-certificates-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *map(str, libraries)]), LEAN_NUM_THREADS="1")
        for path in sources:
            memory_info = Path("/proc/meminfo")
            if memory_info.exists():
                available_kib = int(next(line.split()[1] for line in memory_info.read_text().splitlines()
                                         if line.startswith("MemAvailable:")))
                if available_kib < (args.max_memory + 512) * 1024:
                    raise SystemExit("Insufficient memory headroom before " + path.name)
            transcript += ["START " + path.stem]
            (output_dir / "compiler.log").write_text("\n".join(transcript))
            started = time.monotonic()
            try:
                result = subprocess.run([args.lean, "-j1", "-M" + str(args.max_memory),
                                         "--root=" + str(path.parent),
                                         "-o", str(Path(tmp) / (path.stem + ".olean")), str(path)],
                                        cwd=path.parent, env=env, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, timeout=args.timeout)
            except subprocess.TimeoutExpired as exc:
                partial = exc.stdout or b""
                if isinstance(partial, bytes):
                    partial = partial.decode(errors="replace")
                transcript += [partial, f"TIMEOUT {path.stem}: {args.timeout} seconds"]
                (output_dir / "compiler.log").write_text("\n".join(transcript))
                raise SystemExit("Compiler timeout: " + path.name) from None
            timings[path.stem] = round(time.monotonic() - started, 3)
            transcript += ["MODULE " + path.stem, result.stdout, "EXIT " + str(result.returncode), ""]
            (output_dir / "compiler.log").write_text("\n".join(transcript))
            if result.returncode or re.search(r"\bwarning:", result.stdout):
                raise SystemExit("Compilation failure or warning: " + path.name)
    terminal = result.stdout
    count = re.search(r"AUDIT_COMPLETE (\d+) theorem constants; approved dependencies only", terminal)
    entries = re.findall(r"AUDIT ([^:]+): \[([^]]*)\]", terminal)
    if not count or int(count.group(1)) != len(entries):
        raise SystemExit("Incomplete terminal axiom audit")
    axioms = {a.strip() for _, group in entries for a in group.split(",") if a.strip()}
    if axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axiom dependencies")
    hashed = sources + [ROOT / n for n in ["verify.py", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]]
    receipt = {"status": "passed", "verified_at_utc": datetime.now(timezone.utc).isoformat(),
               "lean": version, "mathlib_revision": revision, "modules": modules,
               "lean_binary_sha256": hashlib.sha256(Path(args.lean).read_bytes()).hexdigest(),
               "compiler_max_memory_mib": args.max_memory, "minimum_reserve_mib": 512,
               "public_theorems": sum(len(re.findall(r"(?m)^theorem\s+", (ROOT / (m + ".lean")).read_text())) for m in modules),
               "audited_theorem_constants": len(entries), "warnings": 0, "axioms": sorted(axioms),
               "module_seconds": timings,
               "sources_sha256": {os.path.relpath(p, ROOT): hashlib.sha256(p.read_bytes()).hexdigest() for p in hashed},
               "audit_declarations": [name for name, _ in entries]}
    (output_dir / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in ["status", "public_theorems", "audited_theorem_constants", "warnings", "axioms"]}, indent=2))


if __name__ == "__main__":
    main()
