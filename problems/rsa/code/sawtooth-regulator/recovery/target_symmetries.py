"""Check the learned residues after swapping factor roles and changing both signs."""
import json,argparse
from concurrent.futures import ProcessPoolExecutor,as_completed
from pathlib import Path

from lift import HERE,recover,threshold
from trained_ratio import search as ratio_hint
from residue_line import decode


def options(n,a,K):
    b=(n*pow(a,-1,K))%K
    return dict(larger=a%K,swapped=b,negated=(-a)%K,negated_swapped=(-b)%K)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("exe",type=Path)
    args=ap.parse_args();exe=args.exe.resolve()
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    rule=json.loads((HERE/"residue-transfer.json").read_text())
    a=rule["a"];K=rule["K"]
    out=dict(small_modulus=K,trained_small={},high_681={},high_512={})
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs={}
        for name,residue in options(n,a,K).items():
            if name=="larger":out["trained_small"][name]=rule["target_deeper"]
            else:jobs[pool.submit(ratio_hint,n,K,residue,1024,1<<40)]=name
        for job in as_completed(jobs):out["trained_small"][jobs[job]]=job.result()
    models=json.loads((HERE/"affine-results.json").read_text())["relations"]
    p=models[0]["recovered"][0]["p"]
    for name,a in options(n,p,1<<threshold(n)).items():
        out["high_681"][name]=recover(n,1<<threshold(n),a)
    for name,a in options(n,p,1<<512).items():
        out["high_512"][name]=decode(n,512,a,exe)
    (HERE/"target-symmetries.json").write_text(json.dumps(out,indent=2)+"\n")
    print({k:(v["positions"],bool(v["answer"])) for k,v in out["trained_small"].items()})
    print({k:(v.get("count"),bool(v["answer"])) for k,v in out["high_681"].items()})
    print({k:(v["best"]["count"],v["status"],bool(v["answer"])) for k,v in out["high_512"].items()})
