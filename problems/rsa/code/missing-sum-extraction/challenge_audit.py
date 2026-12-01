"""Bounded N-only extraction on windows of archived public RSA challenge moduli.

This is a finite interval experiment. No factor-ratio promise is assumed for
the challenges, and a window miss never becomes a global factoring conclusion.
"""
from __future__ import annotations
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter_ns

HERE=Path(__file__).resolve().parent
RSA=HERE.parents[1]
ATLAS=HERE.parent/"atlas-maps"
sys.path.insert(0,str(ATLAS))
from sum_extraction import StreamingIndex, extract_sum


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,default=RSA/"artifacts/missing-sum-extraction")
    ap.add_argument("--inputs",type=Path,default=RSA/"artifacts/missing-sum-extraction/rsa-values.json")
    ap.add_argument("--window-bits",type=int,default=24)
    ap.add_argument("--windows",type=int,default=8)
    ap.add_argument("--max-blocks",type=int,default=16384)
    ap.add_argument("--dyadic-bits",type=int,default=0)
    ap.add_argument("--triadic-power",type=int,default=0)
    ap.add_argument("--label",default="challenge-windows")
    args=ap.parse_args()
    if not 0<=args.window_bits<=32 or args.windows<2:
        raise ValueError("use 0..32 window bits and at least two windows")
    args.output.mkdir(parents=True,exist_ok=True)
    sources=[Path(__file__),ATLAS/"sum_extraction.py",ATLAS/"progression_fibers.py",
             ATLAS/"power_fiber_search.py",ATLAS/"power_congruences.py",ATLAS/"residues.py"]
    hashes={str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest() for p in sources}
    raw=json.loads(args.inputs.read_text())
    targets=sorted(((k,int(v[0])) for k,v in raw.items() if len(v)==1),key=lambda kv:kv[1].bit_length())
    shared=StreamingIndex(dyadic_bits=args.dyadic_bits,triadic_power=args.triadic_power)
    rows=[]
    stop_factor=None
    global_start=perf_counter_ns()
    for name,n in targets:
        lo=isqrt(n-1)+1
        hi=isqrt(9*n//8)
        width=1<<args.window_bits
        if hi-lo+1<args.windows*width:
            raise ValueError("windows overlap; choose a smaller width")
        for j in range(args.windows):
            start=lo+(hi-lo-width+1)*j//(args.windows-1)
            end=start+width-1
            result=extract_sum(n,2*start,2*end,shared=shared,
                               max_blocks=args.max_blocks,max_squares=100000)
            result.update({"label":"RSA-"+name,"window_index":j,
                           "half_sum_start":str(start),"half_sum_end":str(end),
                           "requested_half_sum_positions":width})
            if result["status"]=="exhausted":
                assert result["pair"] is None and int(result["covered_sum_through"])==2*end
            if result["pair"]:
                q,p=result["pair"]
                assert 1<q<=p and p*q==n and 2*start<=p+q<=2*end
                stop_factor={"label":"RSA-"+name,"p":str(p),"q":str(q)}
            rows.append(result)
            if stop_factor:
                break
        print(json.dumps({"label":"RSA-"+name,"windows_completed":sum(r["label"]=="RSA-"+name for r in rows),
                          "factor":stop_factor}),flush=True)
        if stop_factor:
            break
    elapsed=perf_counter_ns()-global_start
    assert hashes=={str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest() for p in sources}, "source changed during run"
    result={
        "source_sha256":hashes,
        "input_sha256":sha256(args.inputs.read_bytes()).hexdigest(),
        "environment":{"python":sys.version,"platform":platform.platform(),
                       "peak_process_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
        "design":{
            "selection":"28 entries with no factors in repository archive; no claim about present global factoring status",
            "window_rule":"8 (or --windows) equally spaced starts over ceil(sqrt(N))..floor(sqrt(9N/8)), each with 2^window_bits half-sum positions",
            "window_bits":args.window_bits,"windows_per_target":args.windows,
            "max_blocks_per_window":args.max_blocks,"max_exact_squares_per_window":100000,
            "dyadic_bits":args.dyadic_bits,"triadic_power":args.triadic_power,
            "ratio_promise":"No factor-ratio promise asserted for challenge integers. Window endpoints are public N-only locations; each exhausted interval is locally excluded.",
            "factor_labels_used":False,"early_stop":"stop the entire challenge experiment on the first verified factor",
            "prior_work":"Repository already records much larger initial Fermat exclusions. The first windows here are regressions, not improved prefix bounds.",
        },
        "shared_index":{"build_ns":shared.build_ns,"diagnostics_ns":shared.diagnostics_ns,
                        "serialized_bytes":shared.serialized_bytes,"python_graph_bytes":shared.python_graph_bytes},
        "summary":{"queries":len(rows),"target_count":len({r["label"] for r in rows}),
                   "statuses":dict(Counter(r["status"] for r in rows)),"factor":stop_factor,
                   "requested_half_sum_positions":sum(r["requested_half_sum_positions"] for r in rows),
                   "fully_excluded_half_sum_positions":sum(r["requested_half_sum_positions"] for r in rows if r["status"]=="exhausted"),
                   "screened_projected_positions":sum(r["projected_positions"] for r in rows),
                   "blocks":sum(r["blocks"] for r in rows),
                   "local_survivors":sum(r["local_survivors"] for r in rows),
                   "square_tests":sum(r["square_tests"] for r in rows),
                   "T_setup_ns":sum(r["setup_ns"] for r in rows),
                   "T_online_ns":sum(r["online_ns"] for r in rows),
                   "T_verify_ns":sum(r["verify_ns"] for r in rows),"driver_ns":elapsed},
        "queries":rows,
    }
    dest=args.output/(args.label+".json")
    dest.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"output":str(dest),"summary":result["summary"]},indent=2))


if __name__=="__main__":
    main()
