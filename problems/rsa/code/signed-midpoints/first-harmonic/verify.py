"""Independently replay the saved product-only paths and score the toy zeta values."""
from collections import Counter
import json
from math import isqrt, log2
from pathlib import Path
from statistics import median
import mpmath as mp
from bounds import feasible

ROOT = Path(__file__).resolve().parent / "data"


def load(name):
    return json.loads((ROOT / (name + ".json")).read_text())


def main():
    mp.mp.dps = 75
    outcomes = []
    for rec in load("ordinary-zeta"):
        n = rec["n"]
        total = mp.log(n)
        root = mp.sqrt(max(mp.mpf(0), total**2 - 2*rec["ordinary_zeta_coefficient"]))
        p = int(mp.nint(mp.sqrt(n)*mp.exp(root/2)))
        assert 1 < p < n and n % p == 0
        q = n // p
        m = (n.bit_length()+1)//2-1
        truth = 4*mp.sin(mp.pi*m*mp.log(mp.mpf(p)/q)/total)**2
        outcomes.append({"n":n, "p_from_zeta":p, "q_verified":q,
                         "coefficient_absolute_error":float(abs(rec["ordinary_zeta_coefficient"]-2*mp.log(p)*mp.log(q))),
                         "reading_absolute_error":float(abs(rec["harmonic_reading"]-truth))})
    paths = load("full-paths")
    by_bits = {}
    medium_primes = set()
    for bits in range(24,97,8):
        tag = f"bits{bits}"
        answers, inputs, intervals = (load(tag + s) for s in ("-answers","-products","-blocks"))
        lengths, counts = [], Counter()
        for name, val in inputs.items():
            n = int(val)
            p, q = map(int, answers[name])
            medium_primes.update((p,q))
            result = paths[name]
            assert (p,q)==(int(result["p"]),int(result["q"])) and q*p==n
            a, b = feasible(n)
            for index, (where, side) in enumerate(result["path"]):
                t = (a+b)//2
                assert t==int(where) and side==("L" if p<t else "R" if p>t else "=")
                if index == 0:
                    assert intervals[name]["direction"]=={"L":"left","R":"right","=":"equal"}[side]
                if side=="=":
                    assert index+1 == len(result["path"]) and t==p
                elif side=="L":
                    b=t-1
                else:
                    a=t+1
            assert result["path"][-1][1]=="="
            lengths.append(len(result["path"]))
            counts.update(side for _,side in result["path"])
        by_bits[str(bits)] = {"products":len(inputs),"min_probes":min(lengths),"max_probes":max(lengths),"path_symbols":dict(counts)}
    limit=isqrt(max(medium_primes))
    sieve=bytearray([1])*(limit+1);sieve[:2]=bytes(2)
    for d in range(2,isqrt(limit)+1):
        if sieve[d]:
            sieve[d*d::d]=bytes((limit-d*d)//d+1)
    small_primes=[i for i,flag in enumerate(sieve) if flag]
    for v in medium_primes:
        for prime in small_primes:
            if prime*prime>v:
                break
            assert v%prime, "a reported factor is composite"
    huge = load("holdout-products")
    widths = [u-l+1 for n in huge.values() for l,u in [feasible(int(n))]]
    extra = {"medium_paths":by_bits, "small_distinct_primes_trial_division_verified":len(medium_primes),
             "zeta_toy_recovery":outcomes,
             "median_log2_sqrt_width":median(log2(w)/2 for w in widths),
             "size_threshold":float(mp.exp(-mp.acos(mp.mpf(255)/256)*2*mp.log(2**1024-1)/(2*mp.pi*1023+mp.acos(mp.mpf(255)/256))))}
    (ROOT/"verification.json").write_text(json.dumps(extra,indent=2)+"\n")
    print("Checked",len(paths),"complete paths and",len(outcomes),"recoveries from numerical ordinary-zeta quadrature.")


if __name__=="__main__":
    main()
