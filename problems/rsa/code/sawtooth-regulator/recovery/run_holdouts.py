"""Score the fixed product-only searches on new controls and revalidate the prime factors."""
from concurrent.futures import ProcessPoolExecutor,as_completed
import argparse,json
from pathlib import Path

from ratio_search import search,HERE


def prove(row):
    from cypari import pari
    pari.allocatemem(128<<20,1<<30,silent=True)
    output={}
    for k in ("p","q"):
        proof=pari(row[k]).primecert()
        assert int(proof.primecertisvalid())==1
        out=json.loads(str(proof))
        assert out[0][0]==row[k]
        output[k]=out
    (HERE/"certificates"/(row["id"]+".json")).write_text(json.dumps(output,separators=(",",":"))+"\n")
    return row["id"]


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("task",choices=["prove","ratio"])
    ap.add_argument("--exe",type=Path,default=HERE/"ratio_sieve")
    args=ap.parse_args()
    (HERE/"certificates").mkdir(exist_ok=True)
    if args.task=="prove":
        ref=json.loads((HERE/"holdout-reference.json").read_text())
        with ProcessPoolExecutor(max_workers=3) as pool:
            for label in pool.map(prove,ref):
                print("certified",label,flush=True)
    else:
        public=json.loads((HERE/"holdouts.json").read_text())
        with ProcessPoolExecutor(max_workers=4) as pool:
            jobs={pool.submit(search,r["n"],args.exe.resolve(),384,1<<33):r["id"] for r in public}
            for j in as_completed(jobs):
                data=j.result()
                (HERE/"ratio-results"/(jobs[j]+".json")).write_text(json.dumps(data,indent=2)+"\n")
                print(jobs[j],bool(data["answer"]),data["seconds"],flush=True)
