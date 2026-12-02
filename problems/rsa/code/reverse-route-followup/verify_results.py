#!/usr/bin/env python3
"""Check frozen route witnesses without importing a solver or its encoding."""
from pathlib import Path
import hashlib,json,time
HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/'artifacts/reverse-route-followup'

def primes(b):
 return [p for p in range(2,b) if all(p%d for d in range(2,p))]

def check(path):
 d=json.loads(path.read_text())
 if not isinstance(d,dict) or d.get('status')!='sat' or 'routes' not in d:return None
 n=d['operand_width'];assert n in (4,5)
 b=1<<n;c=d.get('q2_sentinel',d.get('sentinel',0));raw=d['encoding']=='raw'
 expected={(p,q) for p in primes(b) for q in primes(b) if p>q}
 assert {(r['p'],r['q']) for r in d['routes']}==expected
 assert len(d['routes'])==len(expected)
 seen=set();transition={};hamming=0;total=0;longest=0
 for r in d['routes']:
  p,q=r['p'],r['q'];words=r['words'];target=b*p+(q if raw else c if q==2 else q-1)
  assert r['root']==p*q and r['target']==target
  assert words[0]==p*q and words[-1]==target
  assert all(0<=w<b*b for w in words)
  assert len(words)==len(set(words)) and not seen.intersection(words)
  seen.update(words)
  for a,z in zip(words,words[1:]):
   assert (a^z).bit_count()==1
   assert a not in transition;transition[a]=z
  h=(p*q^target).bit_count();length=len(words)-1
  assert length>=h
  hamming+=h;total+=length;longest=max(longest,length)
 for w in range(b*b):
  z=transition.get(w,w)
  assert 0<=z<b*b and (w^z).bit_count() in (0,1)
 for p,q in expected:
  w=p*q
  for _ in range(longest):w=transition.get(w,w)
  assert transition.get(w,w)==w
  decoded_q=w%b if raw else 2 if w%b==c else w%b+1
  assert w//b==p and decoded_q==q
 return dict(file=str(path.relative_to(DATA)),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
  n=n,sentinel=None if raw else c,pairs=len(expected),total_edges=total,hamming_sum=hamming,
  all_shortest=total==hamming,max_edges=longest,occupied_words=len(seen),all_decoded=True)

def main():
 start=time.perf_counter()
 files=sorted((DATA/'packing').glob('*.json'))+sorted((DATA/'alternative_results').glob('*/result.json'))
 rows=[r for p in files if (r:=check(p)) is not None]
 ps=primes(32);pairs=[(p,q) for p in ps for q in ps if p>q]
 costs=[sum((p*q^(32*p+(c if q==2 else q-1))).bit_count() for p,q in pairs) for c in range(32)]
 assert [(c,h) for c,h in enumerate(costs) if h<316]==[(14,314)]
 result=dict(method='Independent integer checks, no solver imports.',all_verified=True,
  witness_families=len(rows),seconds=time.perf_counter()-start,rows=rows,
  constant_sentinel_hamming_sums=costs,
  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  limitations=['This checks finite witnesses; universal optimality is established in the Lean files.',
   'Tables are compiled from known small prime pairs; no uniform efficient synthesis claim.'])
 (DATA/'independent-verification.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))

if __name__=='__main__':main()
