"""Construct each public portfolio before reading any reference factors."""
from pathlib import Path
from math import gcd, log2, prod
from statistics import median
import json, sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from decoder import from_directions, combine, recover
from public import propose, split_boundary


def main():
    records=json.loads((ROOT/"data/examples.json").read_text())
    examples={str(x["label"]):int(x["N"]) for x in records}
    controls={f"C{i:03}":int(v) for i,v in enumerate((ROOT/"data/independent-2048.txt").read_text().splitlines())}
    blind={}
    for key,N in (examples|controls).items():
        first,selected=propose(N)
        hints=from_directions(N,selected)
        factors,info=recover(N,hints,errors=8)
        blind[key]=dict(first=combine(from_directions(N,first)),selected=combine(hints),
            recovered=bool(factors),determinant_checked=info["status"]=="short row verified",
            reflection=bool(split_boundary(N)),lim=info.get("guaranteed_agreement_bits"))
    labels={str(x["label"]):int(x["p"]) for x in json.loads((ROOT/"checks/example_labels.json").read_text())}
    labels.update({f"C{i:03}":min(map(int,v)) for i,v in enumerate(json.loads((ROOT/"checks/control_labels.json").read_text()))})
    for key,record in blind.items():
        p=labels[key]
        for kind in ("first","selected"):
            M,A,B=record.pop(kind)
            record[kind+"_agreement_log2"]=round(log2(gcd(M,p*p+A*p+B)),5)
    out={}
    for group,keys in (("examples",examples),("controls",controls)):
        rows=[blind[k] for k in keys]
        out[group]=dict(total=len(rows),recovered=sum(r["recovered"] for r in rows),
            checked=sum(r["determinant_checked"] for r in rows),boundary_hits=sum(r["reflection"] for r in rows),
            min_guaranteed_bits=min(r["lim"] for r in rows))
        for kind in ("first","selected"):
            values=[r[kind+"_agreement_log2"] for r in rows]
            out[group][kind+"_median_max"]=[median(values), max(values)]
    print(out,flush=True)
    (ROOT/"checks/public_trials.json").write_text(json.dumps(dict(summary=out,cases=blind),indent=2)+"\n")


if __name__=="__main__":
    main()
