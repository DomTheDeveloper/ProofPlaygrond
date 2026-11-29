"""Time the earlier complete interval search on the same selected toy products."""
import argparse
from pathlib import Path
from time import perf_counter
import tempfile
import subprocess
import sys
from types import SimpleNamespace
import zipfile
import json

DATA=Path(__file__).resolve().parent/"data"


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("previous_zip",type=Path)
    args=p.parse_args();results={}
    cases=json.loads((DATA/"small-inputs.json").read_text())
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        with zipfile.ZipFile(args.previous_zip) as z:
            for name in ("run_public.py","bounds.py","block_read.cpp","trace_trials.py"):
                (work/name).write_bytes(z.read(name))
        sys.path.insert(0,str(work))
        from run_public import blocks_run
        from trace_trials import search
        exe=work/"blocks"
        subprocess.run(["g++","-O3","-std=c++17",str(work/"block_read.cpp"),
                        "-lgmpxx","-lgmp","-o",str(exe)],check=True)
        for bits in (40,48,52,56,64,72):
            key=f"new-{bits}-01";n=int(cases[key])
            opt=SimpleNamespace(exe=exe,degree=131072,maxblocks=12000000)
            start=perf_counter(); initial=blocks_run(n,opt); path=search(n,initial,exe)
            seconds=perf_counter()-start
            assert int(path["p"])*int(path["q"])==n
            results[key]={"seconds_full_previous_search":seconds,"midpoint_probes":len(path["path"])}
    (DATA/"previous-method-timings.json").write_text(json.dumps(results,indent=2)+"\n")
    print(results)


if __name__=="__main__":
    main()
