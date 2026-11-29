"""Hold out each fourth input, derive the residue from a recovered anchor, and test the target."""
from pathlib import Path
import argparse,json
from lift import HERE,domain,threshold,recover
from residue_line import decode

def run(exe):
    public={r["id"]:r["n"] for r in json.loads((HERE/"mixed-inputs.json").read_text())}
    data=json.loads((HERE/"mixed-affine-results.json").read_text())
    n=int(json.loads((HERE/"number-15.json").read_text())["n"])
    lifts=[]
    for relation in data["relations"]:
        held,=set(relation["all_members"])-set(relation["anchors"])
        a=relation["recovered"][0]["p"]
        target=public[held]
        bits=threshold(target)
        fit=recover(target,1<<bits,a)
        expected=relation["all_members"][held][0]
        assert fit["answer"]==[expected["p"],expected["q"]]
        target_row=recover(n,1<<threshold(n),a)
        result=dict(held_out=held,anchor=relation["recovered"][0]["id"],bits=bits,
                    holdout_fit=fit,target_fit=target_row)
        for tag,N in (("holdout_512",target),("target_512",n)):
            result[tag]=decode(N,512,a,exe)
        lifts.append(result)
    L,U,Q,S=domain(n)
    table=[]
    for dep in (0,128,256,512,768,960):
        # The largest child has ceil((U-L+1)/2^depth) integers.
        width=(U-L)//(1<<dep)
        k=1
        while (width//(1<<k))**2 >= 1<<k:k+=1
        table.append(dict(decisions=dep,uniform_sufficient_bits=k))
    out=dict(transfers=lifts,target_minimum_sufficient_bits=threshold(n),depth_bounds=table)
    (HERE/"lift-transfers.json").write_text(json.dumps(out,indent=2)+"\n")
    for r in lifts:
        g=r["holdout_512"]
        print(r["held_out"],r["bits"],r["holdout_fit"]["count"],g["status"],g["best"]["count"].bit_length(),
              bool(g["answer"]),r["target_fit"].get("count"),r["target_512"]["status"],
              r["target_512"]["best"]["count"],flush=True)
if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("executable",type=Path)
    run(parser.parse_args().executable.resolve())
