"""Verify product-only inputs, signed results, baseline totals, and the Lean axiom audit."""
from math import prod
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]


def load(p):
    return json.loads((ROOT/p).read_text())


def cli(*args):
    raw=subprocess.check_output([sys.executable,str(ROOT/'factor.py'),*args],text=True)
    return json.loads(raw)


def main():
    assert cli("2501","--sum-search")["factors"]==[61,41]
    totals=load("checks/public_trials.json")["summary"]
    assert [totals[g]["recovered"] for g in ("examples","controls")]==[0,0]
    labels=load("checks/control_labels.json")
    inputs=list(map(int,(ROOT/"data/independent-2048.txt").read_text().splitlines()))
    assert len(set(inputs))==len(labels)==128
    assert all(n.bit_length()==2048 and n==prod(map(int,r)) for n,r in zip(inputs,labels))
    for case in load("data/examples.json"):
        label=str(case["label"])
        assert cli("--example",label)["factors"] is None
        assert prod(cli("--example",label,"--supplied-hints")["factors"])==int(case["N"])
    assert int((ROOT/"data/structured-N.txt").read_text())==int(load("checks/structured.json")["N"])
    assert prod(cli("--structured")["factors"])==int(load("checks/structured.json")["N"])
    text=(ROOT/"checks/axioms.txt").read_text()
    lines=[x for x in text.splitlines() if x.startswith("'")]
    assert len(lines)==31
    for line in lines:
        if "does not depend on any axioms" in line:
            continue
        assert "depends on axioms: [" in line
        names=line.split("[")[-1].strip("]").split(", ")
        assert set(names)<= {"propext","Classical.choice","Quot.sound"}, line
    extra=(ROOT/"checks/search_axioms.txt").read_text().splitlines()
    assert len(extra)==3 and all("sorryAx" not in line and "Lean.ofReduceBool" not in line for line in extra)
    assert all("Budget.Search." in line for line in extra)
    print("Public CLI, dataset integrity, three lattice certificates, reflection, and 34 Lean axiom checks passed.")


if __name__=="__main__":
    main()
