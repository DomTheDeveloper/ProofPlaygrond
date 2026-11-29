from cases import N21
from decimal import Decimal as D,localcontext
from math import prod
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
residues=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,251,257,997,65521]
M=(1<<128)*prod(residues)
cells=2048

def gen(batch):
    with localcontext() as ctx:
        ctx.prec=70
        B=D(2)**1024
        L=D(N21)/B
        width=(D(N21).sqrt()/L).ln()
        lines=[f'{N21} {M}']
        for i in range(batch,cells,8):
            t=(D(i)+D('.5'))/cells
            center=int(L*(t*width).exp())
            lines.append(f'{i} {center}')
    return subprocess.run(['./lookalikes'],input='\n'.join(lines)+'\n',capture_output=True,check=True,text=True).stdout
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=8) as pool:
        rows=[x.split() for part in pool.map(gen,range(8)) for x in part.splitlines()]
    rows.sort(key=lambda row:int(row[0]))
    prefixes=[]
    gaps=[]
    err=[]
    for i,ph,qh in rows:
        p,q=int(ph,16),int(qh,16)
        n=p*q
        assert n%M==N21%M and p<q and p.bit_length()==q.bit_length()==1024 and n.bit_length()==2048
        B=D(2)**1024
        l=D(n)/B
        u=D(n).sqrt()
        t=(D(p)/l).ln()/(u/l).ln()
        assert int(t*cells)==int(i)
        err.append(abs(t-(D(i)+D('.5'))/cells))
        prefixes.append(2048-(n^N21).bit_length())
        gaps.append(abs(n-N21))
    assert [int(r[0]) for r in rows]==list(range(cells))
    print('cells',len(rows),'min / max prefix',min(prefixes),max(prefixes),'max relative product diff',f'{D(max(gaps))/D(N21):.3E}','modulus bits',M.bit_length(),'max center error',max(err),'edge example p',*[f'{D(int(rows[j][1],16)):.10E}' for j in (0,-1)])
    Path('lookalikes.tsv').write_text('cell\tp_hex\tq_hex\n'+''.join('\t'.join(r)+'\n' for r in rows))
