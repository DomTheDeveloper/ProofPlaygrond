"""Compare a product-only coverage calculation with blinded factor recovery."""
import csv
import json
from math import asinh, fsum, log1p, sqrt
from pathlib import Path
from sum_search import balanced_domain

here=Path(__file__).resolve().parent


def log_fraction(n,bits,first_untested):
    # u=log(sqrt(N)/p), H=sqrt(N)*cosh(u). The ratio avoids subtracting
    # nearly equal large square roots. Decimal precision is unnecessary here.
    b2=1 << (2*bits)
    u_max=-.5*log1p((n-b2)/b2)
    u=asinh(sqrt(max(0,first_untested**2-n)/n))
    return min(1.,u/u_max)


def summarize(bits):
    data=[]
    for row in csv.DictReader((here/'data'/f'fresh-{bits}-crt-65536.csv').open()):
        n=int(row['N_hex'],16)
        first,last,split=balanced_domain(n,bits//2)
        next_h=min(first+int(row['max_window_width']),last)
        prob=1. if next_h==last else log_fraction(n,bits//2,next_h)
        predicted_direction=1. if next_h>=split else prob
        found=bool(row['recovered_p'])
        decided=bool(row['above'])
        data.append((prob,found,predicted_direction,decided))
    expected=fsum(v[0] for v in data)
    variance=fsum(p*(1-p) for p,*_ in data)
    return {'bits':bits,'n':len(data),'expected_pairs':expected,'actual_pairs':sum(r[1] for r in data),
            'model_sd_count':sqrt(variance),'expected_directions':fsum(r[2] for r in data),
            'actual_directions':sum(r[3] for r in data)}


if __name__=='__main__':
    results=[summarize(b) for b in (80,96,104,112,120,128,144,2048)]
    (here/'coverage_model.json').write_text(json.dumps(results,indent=2)+'\n')
    for r in results:
        print(r['bits'],round(r['expected_pairs'],2),r['actual_pairs'],
              round(r['expected_directions'],2),r['actual_directions'],r['n'])
