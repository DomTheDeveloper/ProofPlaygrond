"""Read only public products. No scoring fixture is loaded by the search."""
import argparse
import json
from math import gcd
from pathlib import Path

from pencils import path_bits,scan,starts


HERE=Path(__file__).resolve().parent


def run(item,depth,jumps,window,twists):
    n=int(item['n'])
    attempts=[]
    answer=None
    for m in twists:
        assert gcd(n,m)==1
        states=[(0,1)]+starts(n,m,jumps)
        for i,state in enumerate(states):
            result=scan(n,m,state,depth if i==0 else window,i==0)
            attempts.append(dict(m=m,start_number=i,start=[str(v) for v in state],**result))
            if result['factor']:
                p,q=sorted([int(result['factor']['gcd']),int(result['factor']['other'])])
                assert p*q==n
                answer=dict(smaller=str(p),larger=str(q))
                if n.bit_length()==2048 and q.bit_length()==1024:
                    answer['balanced_direction_bits']=path_bits(n,q)
                break
        if answer:
            break
    return dict(label=item['label'],n=str(n),depth=depth,jumps=jumps,window=window,
                twists=twists,answer=answer,attempts=attempts)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('label')
    ap.add_argument('--depth',type=int,default=2048)
    ap.add_argument('--jumps',type=int,default=0)
    ap.add_argument('--window',type=int,default=128)
    ap.add_argument('--twists',type=int,nargs='+',default=[1])
    args=ap.parse_args()
    source=[{'label':'number-15',**json.loads((HERE/'target.json').read_text())}] if args.label=='number-15' else json.loads((HERE/'public.json').read_text())
    item=next(x for x in source if x['label']==args.label)
    print(json.dumps(run(item,args.depth,args.jumps,args.window,args.twists),indent=2))
