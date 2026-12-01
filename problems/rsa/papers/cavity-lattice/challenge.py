"""Public RSA-280 from the repository's challenges.txt; equal-width prime promise."""
import math, subprocess, time, pathlib, json
root=pathlib.Path(__file__).resolve().parent
N=1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789
b=464;L=math.isqrt(N)+1;U=min((1<<b)-1,N//(1<<(b-1)));R=math.isqrt(L*U)
results=[]
for name,a,z in [('lower',L,R),('higher',R+1,U)]:
    for n in [1,4,16,64]:
        w=z-a+1;cells=[(a+w*i//n,a+w*(i+1)//n-1) for i in range(n)];rows=[(N,x,y,y,30,2) for x,y in cells]
        t=time.perf_counter();p=subprocess.run([str(root/'count')],input=''.join(' '.join(map(str,row))+'\n' for row in rows),text=True,capture_output=True,check=True);dt=time.perf_counter()-t
        C=list(map(int,p.stdout.split()));assert len(C)==n
        result=dict(side=name,cells=n,zero_cells=sum(c==0 for c in C),log2_total_count=round(math.log2(sum(C)),3),log2_interval_width=round(math.log2(w),3),seconds=dt);results.append(result);print(result,flush=True)
(root/'challenge-results.json').write_text(json.dumps(dict(N=str(N),bits=N.bit_length(),assumed_factor_bits=b,L=str(L),R=str(R),U=str(U),results=results),indent=2)+'\n')
