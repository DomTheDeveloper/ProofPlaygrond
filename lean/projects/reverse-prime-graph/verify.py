#!/usr/bin/env python3
"""Build and audit the complete project. By Dom the Developer."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, env, log):
    started = time.monotonic()
    result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True)
    record = {"command": [Path(args[0]).name] + args[1:],
              "exit_code": result.returncode, "seconds": round(time.monotonic()-started, 6),
              "stdout": result.stdout, "stderr": result.stderr}
    log.append(record)
    if result.returncode:
        print(result.stdout, end=""); print(result.stderr, end="", file=sys.stderr)
        raise RuntimeError("Verification command failed")
    return result.stdout

def declarations(path):
    text = path.read_text()
    ns = re.search(r"^namespace (PrimeGraph\.[A-Za-z0-9_]+)\s*$", text, re.M)
    if not ns:
        raise RuntimeError("Missing project namespace in " + str(path))
    names = re.findall(r"^(?:theorem|lemma) ([A-Za-z0-9_'.]+)", text, re.M)
    return [ns.group(1) + "." + name for name in names]

def module_order(paths):
    names = {"PrimeGraph." + p.stem: p for p in paths}
    visited, active, result = set(), set(), []
    def visit(name):
        if name in visited: return
        if name in active: raise RuntimeError("Import cycle")
        active.add(name)
        for dep in re.findall(r"^import (PrimeGraph\.[A-Za-z0-9_.]+)", names[name].read_text(), re.M):
            if dep not in names: raise RuntimeError("Missing module " + dep)
            visit(dep)
        active.remove(name); visited.add(name); result.append(names[name])
    for name in sorted(names): visit(name)
    return result

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--direct", metavar="LEAN", help="Use a pinned compiler and the caller's LEAN_PATH")
    parser.add_argument("--output", default="verification/local-run.json")
    args = parser.parse_args()
    paths = sorted((ROOT / "PrimeGraph").glob("*.lean"))
    names = [name for path in paths for name in declarations(path)]
    if len(names) != len(set(names)): raise RuntimeError("Duplicate declaration name")
    aggregate = "".join("import PrimeGraph." + path.stem + "\n" for path in paths)
    audit = "import PrimeGraph\n\n" + "".join("#print axioms " + name + "\n" for name in names)
    (ROOT / "PrimeGraph.lean").write_text(aggregate)
    (ROOT / "Audit.lean").write_text(audit)
    out = ROOT / args.output; out.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy(); env["LEAN_NUM_THREADS"] = "1"
    commands = []
    report = {"byline": "Dom the Developer", "status": "running",
              "date_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "mathlib_commit": "56a005855ea17e0b0958f73ec801ae140b0a1679",
              "theorem_count": len(names), "module_count": len(paths)}
    try:
        if args.direct:
            env["LEAN_PATH"] = str(ROOT) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
            version = run([args.direct, "--version"], env, commands).strip()
            if "version 4.35.0" not in version: raise RuntimeError("Wrong Lean version")
            report["compiler"] = version
            for path in module_order(paths):
                rel = str(path.relative_to(ROOT))
                run([args.direct, "-j1", "-DwarningAsError=true", "-o", str(path.relative_to(ROOT).with_suffix(".olean")), rel], env, commands)
                print("Checked", rel, flush=True)
            run([args.direct, "-j1", "-DwarningAsError=true", "-o", "PrimeGraph.olean", "PrimeGraph.lean"], env, commands)
            text = run([args.direct, "-j1", "-DwarningAsError=true", "Audit.lean"], env, commands)
            report["backend"] = "direct compiler with pinned dependency cache"
        else:
            version = run(["lake", "env", "lean", "--version"], env, commands).strip()
            if "version 4.35.0" not in version: raise RuntimeError("Wrong Lean version")
            report["compiler"] = version
            run(["lake", "build", "PrimeGraph"], env, commands)
            text = run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "Audit.lean"], env, commands)
            report["backend"] = "lake"
        deps = {}
        for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            deps[name] = [x.strip() for x in raw.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms", text): deps[name] = []
        if set(deps) != set(names):
            raise RuntimeError("Incomplete axiom audit: " + str(sorted(set(names)-set(deps))))
        bad = {k:v for k,v in deps.items() if set(v)-ALLOWED}
        if bad: raise RuntimeError("Unexpected axioms: " + str(bad))
        (out.parent / "axioms.log").write_text(text)
        report.update({"status": "passed", "axiom_policy": sorted(ALLOWED), "axioms": deps,
                       "modules": [{"file":str(p.relative_to(ROOT)), "sha256":digest(p),
                                    "theorems":len(declarations(p))} for p in paths],
                       "source_hashes": {str(p.relative_to(ROOT)):digest(p) for p in paths+[ROOT/"PrimeGraph.lean",ROOT/"Audit.lean"]}})
        print(json.dumps({"status":"passed","modules":len(paths),"theorems":len(names),"unexpected_axioms":0}))
    except Exception as exc:
        report.update({"status":"failed","error":str(exc)})
        raise
    finally:
        report["commands"] = commands
        out.write_text(json.dumps(report, indent=2)+"\n")

if __name__ == "__main__": main()
