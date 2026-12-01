"""Continue the RSA challenge search in disjoint N-only sum windows.

The seven new windows lie between previously completed windows and outside the
archived initial-prefix exclusions. The run stops at its first verified factor.
"""
from __future__ import annotations
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
RSA = HERE.parents[1]
ATLAS = HERE.parent/"atlas-maps"
sys.path.insert(0,str(ATLAS))
from geniustree import solve
from solve_factor import FactorPlan
from sum_extraction import StreamingIndex


def disjoint_followup_windows(n, old, width, initial_count):
    """Choose the middle of each gap, preserving exact disjointness witnesses."""
    completed = sorted((int(r["half_sum_start"]),int(r["half_sum_end"]))
                       for r in old if r["status"] == "exhausted")
    initial_end = isqrt(n-1)+initial_count
    windows = []
    for (a,b),(c,d) in zip(completed,completed[1:]):
        gap_low,gap_high = max(b+1,initial_end+1),c-1
        if gap_high-gap_low+1 < width:
            raise ValueError("previous intervals leave no gap of the requested size")
        low = gap_low+(gap_high-gap_low+1-width)//2
        high = low+width-1
        assert low > initial_end
        assert all(high<x or low>y for x,y in completed)
        assert all(high<x or low>y for x,y in windows)
        windows.append((low,high))
    return windows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,default=RSA/"artifacts/missing-sum-extraction/solver-challenge-windows.json")
    parser.add_argument("--rsa280-bits",type=int,default=38)
    parser.add_argument("--other-bits",type=int,default=34)
    parser.add_argument("--block-width",type=int,default=16384)
    parser.add_argument("--max-blocks",type=int,default=2000000)
    parser.add_argument("--labels",nargs="*")
    args=parser.parse_args()
    if not 0<=min(args.rsa280_bits,args.other_bits)<=max(args.rsa280_bits,args.other_bits)<=64:
        parser.error("window exponents must be 0..64")
    if args.block_width<1 or args.max_blocks<0:
        parser.error("positive block width and nonnegative block budget required")
    inputs=RSA/"artifacts/missing-sum-extraction/rsa-values.json"
    prior=RSA/"artifacts/missing-sum-extraction/challenge-windows-expanded.json"
    prefix_path=RSA/"experiments/rsa-280/results.csv"
    values=json.loads(inputs.read_text())
    previous=json.loads(prior.read_text())
    with prefix_path.open() as f:
        prefix={r["challenge"]:int(r["deepest_contiguous_half_sums"]) for r in csv.DictReader(f)}
    targets=[(k,int(v[0])) for k,v in values.items() if len(v)==1 and (not args.labels or k in args.labels)]
    targets.sort(key=lambda row:(row[0]!="280",row[1].bit_length(),row[0]))
    if not targets:
        parser.error("no matching archived targets")
    sources=[Path(__file__),ATLAS/"geniustree.py",ATLAS/"solve_factor.py",ATLAS/"sum_extraction.py",
             ATLAS/"progression_fibers.py",ATLAS/"power_fiber_search.py",ATLAS/"power_congruences.py",ATLAS/"residues.py"]
    hashes={str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest() for p in sources}
    constructed=perf_counter_ns()
    shared=StreamingIndex(width=args.block_width,dyadic_bits=10,triadic_power=5)
    constructor_ns=perf_counter_ns()-constructed
    plan=FactorPlan(window_count=0,max_blocks=args.max_blocks,max_squares=1000000,
                    direct_squares=0,multipliers=(),smoothness_seconds=0)
    out={"status":"running", "source_sha256":hashes,
         "input_sha256":sha256(inputs.read_bytes()).hexdigest(),
         "previous_windows_sha256":sha256(prior.read_bytes()).hexdigest(),
         "previous_initial_prefix_sha256":sha256(prefix_path.read_bytes()).hexdigest(),
         "design":{"selection":"archived entries with no recorded factors; RSA-280 first",
                   "new_window_rule":"one centered window in each gap between consecutive previously exhausted windows, also outside archived initial exclusions",
                   "rsa280_half_sum_width":1<<args.rsa280_bits,"other_half_sum_width":1<<args.other_bits,
                   "block_width":args.block_width,"max_blocks_per_target":args.max_blocks,
                   "no_factor_ratio_promise":True,"factor_labels_used":False,
                   "stop":"entire campaign stops on first proper pair verified by multiplication"},
         "shared_index":{"constructor_ns":constructor_ns,"build_ns":shared.build_ns,
                         "diagnostics_ns":shared.diagnostics_ns,"serialized_bytes":shared.serialized_bytes,
                         "python_graph_bytes":shared.python_graph_bytes},
         "environment":{"python":sys.version,"platform":platform.platform()},"targets":[]}
    start=perf_counter_ns()
    for label,n in targets:
        name="RSA-"+label
        old=[r for r in previous["queries"] if r["label"]==name]
        if len(old)!=8:
            raise ValueError("expected eight previous windows per target")
        width=1<<(args.rsa280_bits if label=="280" else args.other_bits)
        windows=disjoint_followup_windows(n,old,width,prefix[name])
        answer=solve(n,factor_search=True,factor_plan=plan,
                     factor_windows=[(2*a,2*b) for a,b in windows],factor_index=shared)
        row={"label":name,"half_sum_windows":[[str(a),str(b)] for a,b in windows],
             "requested_positions":sum(b-a+1 for a,b in windows),"result":answer}
        out["targets"].append(row)
        if answer["pair"]:
            q,p=map(int,answer["pair"])
            assert 1<q<=p and q*p==n
            out["status"]="factor"
            out["factor"]={"label":name,"p":str(p),"q":str(q)}
        print(json.dumps({"label":name,"status":answer["status"],"blocks":answer["blocks"],
                          "square_tests":answer["square_tests"],"seconds":answer["total_ns"]/1e9}),flush=True)
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(json.dumps(out,indent=2)+"\n")
        if out["status"]=="factor":
            break
    out["source_unchanged_during_run"] = hashes=={str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest() for p in sources}
    if not out["source_unchanged_during_run"]:
        raise RuntimeError("source changed during measured run")
    if out["status"]!="factor":
        out["status"]="completed_no_factor"
    attempts=[a["result"] for r in out["targets"] for a in r["result"]["attempts"] if a["stage"]=="sum_window"]
    full=sum((int(a["sum_interval"][1])//2-(int(a["sum_interval"][0])+1)//2+1)
             for a in attempts if a["status"]=="exhausted")
    out["summary"]={"targets":len(out["targets"]),"windows_processed":len(attempts),
                    "window_statuses":dict(Counter(a["status"] for a in attempts)),
                    "requested_half_sum_positions":sum(r["requested_positions"] for r in out["targets"]),
                    "fully_excluded_new_half_sum_positions":full,
                    "blocks":sum(a["blocks"] for a in attempts),
                    "square_tests":sum(a["square_tests"] for a in attempts),
                    "T_build_ns":constructor_ns,"T_setup_ns":sum(r["result"]["setup_ns"] for r in out["targets"]),
                    "T_online_ns":sum(r["result"]["online_ns"] for r in out["targets"]),
                    "T_verify_ns":sum(r["result"]["verify_ns"] for r in out["targets"]),
                    "driver_ns":perf_counter_ns()-start,
                    "peak_process_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    args.output.write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out["summary"],indent=2))


if __name__=="__main__":
    main()
