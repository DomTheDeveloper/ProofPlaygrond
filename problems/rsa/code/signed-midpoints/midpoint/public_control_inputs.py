"""Publish only the eight generated integers to the separate, fixed-window calculation."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent/"results"


def main():
    controls=json.loads((ROOT/"control-products.json").read_text())
    common=json.loads((ROOT/"common-midpoint.json").read_text())
    added={"common-"+s:common[s]["N"] for s in ("left","right")}
    (ROOT/"common-products.json").write_text(json.dumps(added,indent=2)+"\n")
    controls.update(added)
    ids={k:hashlib.sha256(v.encode()).hexdigest()[:20] for k,v in controls.items()}
    (ROOT/"controls-design-labels.json").write_text(json.dumps(ids,indent=2)+"\n")
    out=dict(sorted((ids[k],v) for k,v in controls.items()))
    assert len(out)==8
    (ROOT/"eight-products-only.json").write_text(json.dumps(out,indent=2)+"\n")
if __name__=="__main__":main()
