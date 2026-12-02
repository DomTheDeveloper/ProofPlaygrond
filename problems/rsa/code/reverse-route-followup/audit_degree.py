#!/usr/bin/env python3
"""Independent exhaustive bounded check of the proved partner-degree formula."""
from pathlib import Path
import hashlib,json,platform,time

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/'artifacts/reverse-route-followup/degree'

def expected(k,N):
 if N%8 in (1,7):return max(1,k-3)
 if N%16 in (5,11):return max(1,k-4)
 return max(1,k-5)

def degree(values,n):
 a=list(values)
 for bit in range(n):
  step=1<<bit
  for start in range(0,len(a),2*step):
   for j in range(step):a[start+step+j]^=a[start+j]
 return max((i.bit_count() for i,v in enumerate(a) if v),default=0)

def main():
 start=time.perf_counter();rows=[];total=0
 for k in range(3,12):
  modulus=1<<k;inverses=[pow(p,-1,modulus) for p in range(1,modulus,2)]
  hist={};target_count=0
  for N in range(1,modulus,2):
   observed=degree([(N*v)%modulus for v in inverses],k-1)
   predicted=expected(k,N)
   assert observed==predicted,(k,N,observed,predicted)
   hist[observed]=hist.get(observed,0)+1
   target_count+=1;total+=len(inverses)
  rows.append(dict(k=k,odd_targets=target_count,input_output_pairs=target_count*len(inverses),degree_histogram=hist))
 result=dict(scope='All odd targets and odd operands at every precision k=3..11.',
  method='Word-valued GF(2) Mobius transform; no fitting and no solver.',
  python=platform.python_version(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  all_matched=True,total_input_output_pairs=total,elapsed_seconds=time.perf_counter()-start,rows=rows,
  limitation='Finite verification supports the separate all-width written proof; it is not that proof.')
 OUT.mkdir(parents=True,exist_ok=True)
 (OUT/'exhaustive_degree_audit.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))

if __name__=='__main__':main()
