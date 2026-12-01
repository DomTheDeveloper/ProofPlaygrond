import math, pathlib, json, random, subprocess, tempfile
B=pathlib.Path(__file__).parent
N=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
L=math.isqrt(N)+1;U=2**464-1;V=math.isqrt(L*U);Delta=V-L
# Exact max numerator and denominator of the paired Taylor envelopes; gcd of coefficients is 1.
rows=[]
for d in [2,4,6,928]:
    D=L**(d+2);E=N*Delta**(d+1)
    rows.append(dict(degree=d,D_bits=D.bit_length(),E_bits=E.bit_length(),log2_real_width=math.log2(E)-math.log2(D),gcd_N_D=math.gcd(N,D),affine_reflection_possible=D<=math.factorial(d+1)))
print('RSA lower half',dict(N_bits=N.bit_length(),log2_width=math.log2(Delta),L_bits=L.bit_length(),rows=rows),flush=True)
def coverage(path):
    intervals=[]
    for line in path.read_text().splitlines():
        lo,hi=map(int,line.split());lo=max(L,lo);hi=min(U,hi)
        if lo<=hi:intervals.append((lo,hi))
    intervals.sort();merged=[]
    for lo,hi in intervals:
        if merged and lo<=merged[-1][1]+1:merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
        else:merged.append((lo,hi))
    length=sum(hi-lo+1 for lo,hi in merged);width=U-L+1
    return dict(interval_rows=len(intervals),disjoint_intervals=len(merged),covered_integer_positions=str(length),factor_range_positions=str(width),log2_covered=math.log2(length),log2_range=math.log2(width),fraction=length/width)
for path in sorted(B.glob('rsa280*intervals.tsv')):
    print(path.name,coverage(path),flush=True)
# Compare bounded weighted sieve with unsieved discriminant enumeration.
R=random.Random(20261201);check=0
with tempfile.TemporaryDirectory() as tmp:
    for z in range(200):
        n=R.randrange(100,10000000);w=R.randrange(1,10);steps=R.randrange(1,45)
        truth=False
        for b in range(1,w+1):
            for a in range((b+1)//2,b+1):
                if math.gcd(a,b)!=1:continue
                C=4*a*b*n;k0=math.isqrt(C-1)+1
                for k in range(k0,k0+steps):
                    d=k*k-C;s=math.isqrt(d)
                    if s*s==d:
                        for root in (k-s,k+s):
                            if root%(2*a)==0 and 1<root//(2*a)<n and n%(root//(2*a))==0:truth=True
        p=subprocess.run([str(B/'tip_sieve'),str(n),str(w),str(steps),tmp+'/i.tsv'],capture_output=True,text=True,check=True)
        found='found=1' in p.stdout
        assert found==truth,(n,w,steps,p.stdout,truth)
        check+=1
print('independent weighted controls',check,flush=True)
result={'N':str(N),'range':[str(L),str(U)],'taylor_bounds':rows,'weighted_controls':check,'runs':{path.name:coverage(path) for path in sorted(B.glob('rsa280*intervals.tsv'))}}
(B/'target-results.json').write_text(json.dumps(result,indent=2)+'\n')
