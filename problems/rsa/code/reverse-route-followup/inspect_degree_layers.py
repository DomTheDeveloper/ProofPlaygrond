import json
from pathlib import Path

def anf_top(k,N):
    d=k-3
    a=[((N*pow(1+4*x,-1,1<<k))>>(k-1))&1 for x in range(1<<d)]
    for j in range(d):
        for m in range(1<<d):
            if m>>j&1:a[m]^=a[m^(1<<j)]
    mx=max((m.bit_count() for m,v in enumerate(a) if v),default=0)
    full=(1<<d)-1
    return {'degree':mx, 'full':a[full], 'missing1':[j for j in range(d) if a[full^(1<<j)]],
            'missing2':[(i,j) for i in range(d) for j in range(i+1,d) if a[full^(1<<i)^(1<<j)]]}
rows=[]
for k in range(5,13):
    for N in (1,3,5,7,11,13,17,19,21,27,29,35,37,43,45):
        r={'k':k,'N':N,**anf_top(k,N)};rows.append(r)
        if N in (1,3,5,13): print(r)
(Path(__file__).resolve().parents[2]/'artifacts/reverse-route-followup/degree/top_layers.json').write_text(json.dumps(rows,indent=2))
