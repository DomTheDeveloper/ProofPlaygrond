"""Time seven number-only calls at a common budget on each generated comparison."""
import json
from pathlib import Path
from statistics import median
from time import perf_counter
from factor_search import search

HERE=Path(__file__).resolve().parent

if __name__=='__main__':
    rows=[]
    for item in json.loads((HERE/'public.json').read_text()):
        if item['label']=='number-15':
            continue
        times=[]
        n=int(item['n'])
        for _ in range(7):
            t=perf_counter()
            result=search(n,2048,batch=1)
            times.append(perf_counter()-t)
        if result['factors']:
            assert result['factors'][0]*result['factors'][1]==n
        rows.append(dict(label=item['label'],position=result.get('position'),
                         median_seconds=median(times),factor_found=bool(result['factors'])))
    print(json.dumps(rows,indent=2))
