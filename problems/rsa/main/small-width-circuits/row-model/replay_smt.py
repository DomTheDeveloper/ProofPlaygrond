#!/usr/bin/env python3
"""Replay one saved bounded NCT SMT instance. Dom the Developer."""
import argparse
import hashlib
import json
import resource
import time
from pathlib import Path
import z3

p=argparse.ArgumentParser()
p.add_argument('instance',type=Path)
p.add_argument('--timeout-ms',type=int,default=40000)
a=p.parse_args()
text=a.instance.read_text()
s=z3.Solver()
s.set(timeout=a.timeout_ms)
s.from_string(text)
start=time.perf_counter()
answer=s.check()
result={'instance':a.instance.name,'smt2_sha256':hashlib.sha256(text.encode()).hexdigest(),
        'z3_version':z3.get_version_string(),'result':str(answer),
        'solve_seconds':time.perf_counter()-start,'timeout_ms':a.timeout_ms,
        'statistics':str(s.statistics()),
        'process_peak_rss_kib_linux':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        'status_note':'Solver replay; no independently checked Z3 proof certificate.'}
if answer==z3.unknown: result['reason_unknown']=s.reason_unknown()
out=a.instance.with_suffix('.replay.json')
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
