"""Generate Lean certificates from the published integers and archived controls."""
from math import isqrt
from pathlib import Path
from zipfile import ZipFile
import json
from flint import fmpz_mat
root=Path(__file__).resolve().parents[2]
out=['import SignedMidpoints.Geometry','namespace SignedMidpoints','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
with ZipFile(root/'artifacts/signed-midpoints/RSA-2048-Midpoint-Evidence.zip') as z:
    numbers=[(280,int((Path(__file__).parent/'rsa280/modulus.txt').read_text())),(2048,int(z.read('rsa2048.txt')))]
    for i,row in enumerate(json.loads(z.read('results/eight-product-recoveries.json')).values()):
        p,q=map(int,(row['recovered_p'],row['recovered_q']))
        out.append(f'theorem control{i+1} : ({p}:ℕ)*{q}={p*q} := by decide')
    for j in (1,511,1024,1536,2000):
        pair=json.loads(z.read(f'results/bit-{j}.json'))
        values=[int(pair[k][s]) for k in ('left','right') for s in ('N','p','q')]
        n,p,q,m,a,b=values
        t=(isqrt(n)+2**1024)//2;u=(isqrt(m)+2**1024)//2
        out.append(f'theorem flip{j} : ({p}:ℕ)*{q}={n} ∧ {a}*{b}={m} ∧ Nat.xor {n} {m}=2^{j} ∧ {p}<{t} ∧ {u}<{a} := by decide')
for label,n in numbers:
    bits=n.bit_length();r=isqrt(n);t=(r+2**(bits//2))//2;g=r+isqrt(2**(bits//2)-1-r)
    e=bits//6-3;B=2**e
    matrix=fmpz_mat([[n,0,0],[t,B,0],[0,t*B,B**2]]).lll()
    c,b,a=map(int,matrix.tolist()[0]);a//=B**2;b//=B
    k,rem=divmod(a*t*t-b*t+c,n);assert rem==0
    d=b*b-4*a*c;s=isqrt(max(0,d))
    assert abs(a)*B*B+abs(b)*B+abs(c)<=r and (d<0 or s*s<d<(s+1)**2)
    out.extend([f'def N{label} : ℤ := {n}',f'def R{label} : ℤ := {r}',f'def T{label} : ℤ := {t}',f'def G{label} : ℤ := {g}',
      f'theorem coordinates{label} : R{label}^2<N{label} ∧ N{label}<(R{label}+1)^2 ∧ T{label}=(R{label}+2^{bits//2})/2 ∧ (G{label}-R{label})^2≤2^{bits//2}-1-R{label} ∧ 2^{bits//2}-1-R{label}<(G{label}-R{label}+1)^2 := by decide +kernel',
      f'theorem logRight{label} (p q h : ℤ) (prod : p*q=N{label}) (sum : p+q=2*h) (pos : 0≤h) (le : q≤p) : G{label}<p := by',
      f'  apply empty_left p q h R{label} G{label} sum le pos (by decide +kernel) (by decide +kernel) <;> rw [prod] <;> decide +kernel',
      f'theorem margin{label} (p q : ℤ) (prod : p*q=N{label}) (large : R{label}<p) : 2^{e}< |p-T{label}| := by',
      f'  apply quadratic_exclusion p q N{label} T{label} R{label} (2^{e}) ({a}) ({b}) ({c}) ({k}) {s} prod large',
      f'  · exact lt_trans (by decide +kernel : 0<R{label}) large',
      '  all_goals decide +kernel'])
out.append('end SignedMidpoints')
(root/'lean/projects/signed-midpoints/SignedMidpoints/Instances.lean').write_text('\n'.join(out)+'\n')
