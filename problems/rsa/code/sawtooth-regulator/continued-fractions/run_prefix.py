"""Check contiguous principal convergents and enclose the last denominator exactly."""
from pathlib import Path
from time import perf_counter
import argparse,json,subprocess

HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('label')
    ap.add_argument('--binary',required=True)
    ap.add_argument('--depth',type=int,default=5000000)
    ap.add_argument('--other-depth',type=int,default=500000)
    args=ap.parse_args()
    n=next(x['n'] for x in json.loads((HERE/'public.json').read_text()) if x['label']==args.label)
    receipts=[]
    for m in [1,29,53,61,101,109]:
        t=perf_counter()
        proc=subprocess.run([args.binary,str(args.depth if m==1 else args.other_depth),str(m)],
                            input=n+'\n',text=True,capture_output=True,check=True)
        row=json.loads(proc.stdout)
        row['seconds']=perf_counter()-t
        for side in ('lower','upper'):
            row[f'denominator_{side}_bits']=row['binary_shift']+int(row[f'denominator_{side}_mantissa']).bit_length()
        assert int(row['factor']) or int(row['product_gcd'])==1
        receipts.append(row)
    print(json.dumps(dict(label=args.label,n=n,runs=receipts),indent=2))
