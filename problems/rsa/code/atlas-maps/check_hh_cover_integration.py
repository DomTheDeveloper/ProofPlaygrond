"""Semantic HH integration gate against pinned main, in fresh processes.

Prepare the four baseline files from the commits below and pass their directory
with --baseline-dir. Current sibling production modules supply the dependencies
for both the pinned main entry point and the installed entry point. Worker and
CLI raw outputs live in an automatically removed temporary directory. The final
record retains each excluded measurement path and all observed raw differences;
--output writes that record, otherwise the complete JSON is printed to stdout.
"""

import argparse
import ast
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

ATLAS = Path(__file__).resolve().parent
BASELINE_COMMIT = "cb98c05c5e4a1205a50675215f815191ff338fbf"
COMMON_ANCESTOR = "0898d739b88e1b24ea79ff47da311d4887a6a4e1"
BASELINE_FILES = ("main-geniustree.py", "base-geniustree.py",
                  "main-README.md", "base-README.md")
HH = {"hh_window", "hh_batch", "hh_cover"}
FIXTURES = (35, 65, 77, 91, 143, 247, 47897, 52891)
# Actual measurements only. Counters, payload sizes, budgets, cache flags,
# statuses, models, and theoretical storage bounds remain comparable.
MEASUREMENTS = {
    "elapsed_seconds", "plan_seconds", "build_seconds", "setup_seconds",
    "online_seconds", "verify_seconds", "total_seconds", "seconds",
    "index_reachable_bytes", "retained_working_bytes",
    "python_resident_bytes", "python_traced_peak_bytes",
    "seconds_per_distinct_input", "guard_seconds",
    "source_row_preparation_seconds", "recorded_stage_seconds",
}


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def worker(source, n, options, output):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(ATLAS))
    spec = importlib.util.spec_from_file_location("merge_checked_solver", source)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    started = perf_counter()
    result = module.solve(n, **options)
    elapsed = perf_counter() - started
    dump(output, result)
    print(json.dumps({"wall_seconds": elapsed, "status": result.get("status"),
                      "factors": result.get("factors")}))


def invoke(source, n, options, label, raw_directory):
    output = raw_directory / (label + ".json")
    argv = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", str(source),
            "--number", str(n), "--options", json.dumps(options), "--output", str(output)]
    completed = subprocess.run(argv, cwd=ATLAS, capture_output=True, text=True,
                               env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    if completed.returncode:
        raise AssertionError(f"worker {label} failed: {completed.stderr}")
    return json.loads(output.read_text()), json.loads(completed.stdout)


def differences(left, right, path=()):
    if type(left) is not type(right):
        return [{"path": list(path), "baseline": left, "merged": right}]
    if isinstance(left, dict):
        result = []
        for key in sorted(set(left) | set(right)):
            if key not in left or key not in right:
                result.append({"path": list(path + (key,)), "baseline_present": key in left,
                               "merged_present": key in right})
            else:
                result.extend(differences(left[key], right[key], path + (key,)))
        return result
    if isinstance(left, list):
        if len(left) != len(right):
            return [{"path": list(path), "baseline_length": len(left), "merged_length": len(right)}]
        return [change for i, (a, b) in enumerate(zip(left, right))
                for change in differences(a, b, path + (i,))]
    return [] if left == right else [{"path": list(path), "baseline": left, "merged": right}]


def normalized(value, path=(), measured=False, excluded=None):
    if excluded is None:
        excluded = []
    if isinstance(value, dict):
        return {key: normalized(item, path + (key,), measured or key in MEASUREMENTS, excluded)
                for key, item in value.items()}
    if isinstance(value, list):
        return [normalized(item, path + (i,), measured, excluded) for i, item in enumerate(value)]
    if measured and (value is None or type(value) in (int, float)):
        excluded.append(list(path))
        return "<runtime measurement>"
    return value


def compare(left, right):
    excluded_left, excluded_right = [], []
    nl = normalized(left, excluded=excluded_left)
    nr = normalized(right, excluded=excluded_right)
    semantic = differences(nl, nr)
    assert not semantic, json.dumps(semantic[:10], indent=2)
    assert excluded_left == excluded_right
    payload = json.dumps(nl, sort_keys=True, separators=(",", ":")).encode()
    return {"semantic_equal": True, "semantic_sha256": hashlib.sha256(payload).hexdigest(),
            "excluded_measurement_paths": excluded_left, "raw_differences": differences(left, right)}


def without_hh(profile):
    result = copy.deepcopy(profile)
    for key in HH:
        result.pop(key, None)
        result.get("costs", {}).pop(key, None)
    return result


class RemoveHH(ast.NodeTransformer):
    """Verify that removing only the optional HH additions recovers main."""
    def visit_FunctionDef(self, node):
        if node.name == "solve":
            kept = [(arg, default) for arg, default in zip(node.args.kwonlyargs, node.args.kw_defaults)
                    if arg.arg not in HH]
            node.args.kwonlyargs = [x[0] for x in kept]
            node.args.kw_defaults = [x[1] for x in kept]
        return self.generic_visit(node)

    def visit_If(self, node):
        test = node.test
        if isinstance(test, ast.Compare):
            left = test.left
            if isinstance(left, ast.Name) and left.id in HH:
                return None
            if isinstance(left, ast.Attribute) and left.attr == "hh_window" and isinstance(left.value, ast.Name) and left.value.id == "args":
                return None
        return self.generic_visit(node)

    def visit_Expr(self, node):
        call = node.value
        if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and call.func.attr == "add_argument":
            if call.args and isinstance(call.args[0], ast.Constant) and call.args[0].value in ("--hh-window", "--hh-cover"):
                return None
        return self.generic_visit(node)

    def visit_Call(self, node):
        if isinstance(node.func, ast.Name) and node.func.id == "solve":
            node.keywords = [kw for kw in node.keywords if kw.arg not in HH]
        return self.generic_visit(node)


def cli(arguments, label, raw_directory):
    argv = [sys.executable, "-B", str(ATLAS / "geniustree.py"), *arguments]
    completed = subprocess.run(argv, cwd=ATLAS, capture_output=True, text=True,
                               env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    assert completed.returncode == 0, completed.stderr
    result = json.loads(completed.stdout)
    dump(raw_directory / (label + ".json"), result)
    return result, argv


def rejection(argv, expected_message, label, raw_directory):
    """Require the intended ValueError in a fresh process, with no result output."""
    completed = subprocess.run(argv, cwd=ATLAS, capture_output=True, text=True,
                               env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    evidence = {"returncode": completed.returncode, "stdout": completed.stdout,
                "stderr": completed.stderr, "expected_exception": "ValueError",
                "expected_message": expected_message}
    dump(raw_directory / (label + ".json"), evidence)
    assert completed.returncode == 1, evidence
    assert completed.stdout == "", evidence
    assert completed.stderr.splitlines()[-1:] == ["ValueError: " + expected_message], evidence
    return {**evidence, "rejection_verified": True}


def main(baseline_directory, raw_directory):
    baseline = baseline_directory / "main-geniustree.py"
    installed = ATLAS / "geniustree.py"
    tracked = [baseline, baseline_directory / "base-geniustree.py",
               baseline_directory / "main-README.md",
               baseline_directory / "base-README.md", Path(__file__).resolve(),
               installed, ATLAS / "README.md",
               ATLAS / "factor_portfolio.py", ATLAS / "factor_solver.py",
               ATLAS / "conventional_factors.py", ATLAS / "missing_sum.py", ATLAS / "split_sum.py",
               ATLAS.parent / "residue-lifts/engine.py"]
    before = {str(p): fingerprint(p) for p in tracked}
    main_ast = ast.dump(ast.parse(baseline.read_text()), include_attributes=False)
    merged_ast = ast.dump(RemoveHH().visit(ast.parse(installed.read_text())), include_attributes=False)
    assert main_ast == merged_ast
    assert (ATLAS / "README.md").read_bytes().startswith((baseline_directory / "main-README.md").read_bytes())
    started = perf_counter()
    defaults = []
    for n in FIXTURES:
        left, left_time = invoke(baseline, n, {}, f"default-{n}-main", raw_directory)
        right, right_time = invoke(installed, n, {}, f"default-{n}-merged", raw_directory)
        defaults.append({"N": n, **compare(left, right), "baseline_run": left_time,
                         "merged_run": right_time, "status": right["status"], "factors": right["factors"]})
    left, _ = invoke(baseline, 100160063, {}, "cover-default-main", raw_directory)
    right, _ = invoke(installed, 100160063, {"hh_cover": {}}, "cover-default-merged", raw_directory)
    cover_comparison = compare(left, without_hh(right))
    assert right["hh_cover"]["status"] == "factor" and right["hh_cover"]["factor_pair"] == [10007, 10009]
    assert right["status"] == "factored" and right["factors"] == [10007, 10009]
    assert right["factorization"]["verified"]
    cover_result = {"hh_status": right["hh_cover"]["status"], "hh_via": right["hh_cover"]["via"],
                    "factor_pair": right["hh_cover"]["factor_pair"], "main_status": right["status"],
                    "main_comparison": cover_comparison}

    options = {"sieve_index_limit": 0, "minus3_blocks": 0, "two_square_steps": 0,
               "include_catalog": False, "power_degrees": [1, 2, 6],
               "tooth_bounds": [210, 230], "tooth_max_blocks": 2,
               "tooth_max_squares": 2, "tooth_trace": True,
               "sum_window": [430, 446], "sum_strategy": "split_crt",
               "split_sum_options": {"max_candidates": 8},
               "factor_options": {"sum_candidates": 8}}
    hh_options = {"hh_window": [1, 8, 15, 2, 0, 20], "hh_cover": {},
                  "hh_batch": {"rows": [[1, 8, 15, 2], [1, 8, 15, 2]],
                               "window": [0, 20], "primes": [3, 5], "mode": "filter"}}
    left, _ = invoke(baseline, 47897, options, "all-options-main", raw_directory)
    right, _ = invoke(installed, 47897, {**options, **hh_options}, "all-options-merged", raw_directory)
    coexist = compare(left, without_hh(right))
    assert right["hh_window"]["candidates"][0]["factor_pair"] == [211, 227]
    assert right["hh_batch"]["factor_hits"] and right["hh_batch"]["factor_hits"][0]["factor_pair"] == [211, 227]
    assert right["hh_cover"]["factor_pair"] == [211, 227]
    assert right["sum_search"]["factors"] == [211, 227]
    assert not right["catalog_included"] and "A_catalog" not in right
    coexist.update(options=options, hh_options=hh_options,
                   main_status=right["status"], main_factors=right["factors"],
                   all_hh_interfaces_verified=True, split_crt_factor=right["sum_search"]["factors"])

    cli_result, cli_argv = cli(["100160063", "--hh-cover"], "cli-hh-cover-default", raw_directory)
    api_result = json.loads((raw_directory / "cover-default-merged.json").read_text())
    cli_comparison = compare(api_result, cli_result)
    off, off_argv = cli(["47897", "--hh-cover", "--no-factor-search", "--no-catalog"], "cli-hh-cover-no-portfolio", raw_directory)
    assert off["status"] == "not_run" and off["factors"] is None
    assert "factorization" not in off and not off["catalog_included"]
    assert off["hh_cover"]["factor_pair"] == [211, 227]

    api_rejections = []
    for key in ("hh_window", "hh_batch", "hh_cover"):
        conflicting = {"factor_only": True, key: hh_options[key]}
        worker_output = raw_directory / ("rejected-worker-" + key + ".json")
        argv = [sys.executable, "-B", str(Path(__file__).resolve()),
                "--worker", str(installed), "--number", "47897",
                "--options", json.dumps(conflicting), "--output", str(worker_output)]
        checked = rejection(argv, "factor_only cannot be combined with " + key,
                            "reject-api-" + key, raw_directory)
        assert not worker_output.exists(), "rejected API request wrote a result"
        api_rejections.append({"N": 47897, "hh_option": key,
                               "options": conflicting, **checked})
    reject_cli_argv = [sys.executable, "-B", str(installed),
                       "47897", "--factor-only", "--hh-cover"]
    cli_rejection = rejection(reject_cli_argv,
                              "factor_only cannot be combined with hh_cover",
                              "reject-cli-factor-only-hh-cover", raw_directory)
    cli_rejection["argv"] = reject_cli_argv

    after = {str(p): fingerprint(p) for p in tracked}
    assert before == after, "source changed during merge checks"
    record = {"status": "passed", "baseline_commit": BASELINE_COMMIT,
              "common_ancestor": COMMON_ANCESTOR,
              "merge_conflicts": [{"file": "geniustree.py", "count": 1,
                                    "region": "solve signature and incoming docstring",
                                    "resolution": "retain every main argument and docstring; append all three HH keywords"}],
              "main_ast_preserved_after_removing_only_hh_additions": True,
              "main_readme_preserved_verbatim_as_prefix": True,
              "default_fixtures": defaults, "default_cover_api": cover_result,
              "new_and_existing_option_coexistence": coexist,
              "cli_default_cover": {"argv": cli_argv, "comparison_to_api": cli_comparison},
              "cli_explicit_hh_without_portfolio": {"argv": off_argv, "status": off["status"],
                                                   "hh_factor_pair": off["hh_cover"]["factor_pair"]},
              "factor_only_hh_rejections": {"api": api_rejections, "cli": cli_rejection},
              "measurement_policy": {"scalar_key_allowlist": sorted(MEASUREMENTS),
                                     "key_presence_preserved": True,
                                     "cache_flags_and_operation_counters_preserved": True,
                                     "fresh_process_for_each_call": True},
              "source_sha256": after, "elapsed_seconds": perf_counter()-started,
              "environment": {"python": sys.version, "platform": platform.platform()},
              "reproduce": [sys.executable, "-B", str(Path(__file__).resolve()),
                            "--baseline-dir", str(baseline_directory)],
              "scope": "integration regression and declared fixtures; no factoring-performance comparison"}
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline-dir", type=Path,
                        help="directory containing the four files from the pinned commits")
    parser.add_argument("--output", type=Path,
                        help="write the final JSON record here; default: stdout")
    parser.add_argument("--worker", help=argparse.SUPPRESS)
    parser.add_argument("--number", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--options", default="{}", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        if args.number is None or args.output is None:
            parser.error("internal worker requires --number and --output")
        worker(Path(args.worker), args.number, json.loads(args.options), args.output)
    else:
        if args.baseline_dir is None:
            parser.error("--baseline-dir is required")
        baseline_directory = args.baseline_dir.resolve()
        missing = [name for name in BASELINE_FILES
                   if not (baseline_directory / name).is_file()]
        if missing:
            parser.error("baseline directory is missing: " + ", ".join(missing))
        with TemporaryDirectory(prefix="hh-cover-integration-") as raw:
            record = main(baseline_directory, Path(raw))
        if args.output is None:
            print(json.dumps(record, indent=2))
        else:
            output = args.output.resolve()
            output.parent.mkdir(parents=True, exist_ok=True)
            record["reproduce"].extend(["--output", str(output)])
            dump(output, record)
            print(json.dumps({"status": record["status"],
                              "default_fixtures": len(record["default_fixtures"]),
                              "main_ast_preserved": True,
                              "all_hh_interfaces_verified": True,
                              "factor_only_api_rejections": len(record["factor_only_hh_rejections"]["api"]),
                              "factor_only_cli_rejections": 1,
                              "elapsed_seconds": record["elapsed_seconds"],
                              "checker_sha256": fingerprint(Path(__file__).resolve()),
                              "artifact": str(output)}, indent=2))
