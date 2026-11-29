"""Score ranked lists of eight public carry predictions against exact arithmetic."""
import csv
import json
from collections import defaultdict
from pathlib import Path

from carry_math import carryless, decode
from combined import load_model
from public_models import ranked_masks

ROOT = Path(__file__).resolve().parent


def main():
    model=load_model()
    stats=defaultdict(lambda: dict(n=0,hits=0,covered=0,tests=0,combined=0,added_to_previous=0))
    with (ROOT/'fixtures.csv').open() as f, (ROOT/'outcomes.csv').open() as old, (ROOT/'ranked-outcomes.csv').open('w') as dest:
        out=csv.writer(dest)
        out.writerow(['panel','id','bits','list_size','true_mask_on_list','factor_recovered','divisors_checked','combined'])
        for row,base in zip(csv.DictReader(f),csv.DictReader(old),strict=True):
            assert row['panel']==base['panel'] and row['id']==base['id']
            n,p,q=map(int,(row['N'],row['p'],row['q']))
            w=(n.bit_length()+1)//2
            masks=ranked_masks(n,w,model)
            pair,counts,tried=decode(n,w,masks)
            assert len(masks)==len(counts)==len(set(masks))==8
            assert pair is None or pair==tuple(sorted((p,q)))
            true=n^carryless(p,q)
            cover=true in masks
            assert not cover or pair is not None
            union=int(bool(pair) or bool(int(base['public_union'])))
            out.writerow([row['panel'],row['id'],row['bits'],len(masks),int(cover),int(bool(pair)),tried,union])
            for key in (row['panel']+'/all',row['panel']+'/'+row['bits']):
                stats[key]['n']+=1
                stats[key]['hits']+=int(bool(pair))
                stats[key]['covered']+=int(cover)
                stats[key]['tests']+=tried
                stats[key]['combined']+=union
                stats[key]['added_to_previous']+=union-int(base['earlier_public'])
    (ROOT/'ranked-results.json').write_text(json.dumps(dict(stats),indent=2)+'\n')
    for k,a in stats.items():
        if k.endswith('/all'):
            print(k,a)

if __name__=='__main__':
    main()
