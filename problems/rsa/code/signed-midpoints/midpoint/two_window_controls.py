"""Apply identical public windows to the opaque list of eight constructed products."""
import json,subprocess
from math import isqrt
from tempfile import TemporaryDirectory
from pathlib import Path
from joint_characters import integer_cut
ROOT=Path(__file__).resolve().parent


def main():
    products=json.loads((ROOT/"results"/"eight-products-only.json").read_text())
    K=1<<20;requests=[]
    for key,raw in products.items():
        n=int(raw);t=integer_cut(n);h=(t*t+n)//(2*t)
        for band,beg in (("arithmetic",h-(K//2)+1),("diagonal",isqrt(n)+1)):
            requests.append((key+"-"+band,n,beg))
    with TemporaryDirectory() as td:
        exe=Path(td)/"local-square-checks"
        subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"half_sum_sieve.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        raw="".join(f"{k} {n} {b} {K}\n" for k,n,b in requests)
        out=subprocess.run([exe],input=raw,text=True,capture_output=True,check=True)
    records={}
    for line,(name,n,base) in zip(out.stdout.splitlines(),requests,strict=True):
        a=line.split();key,band=name.split("-")
        assert a[0]==name and int(a[10])==len(a)-11
        row=records.setdefault(key,{"windows":{}})
        row["windows"][band]=int(a[10])
        for offset in map(int,a[11:]):
            h=base+offset;z=isqrt(h*h-n)
            if z*z==h*h-n:
                p,q=h+z,h-z
                assert p*q==n and q>1
                row.update(recovered_p=str(p),recovered_q=str(q),successful_window=band)
    assert len(records)==8 and all("recovered_p" in x for x in records.values())
    (ROOT/"results"/"eight-product-recoveries.json").write_text(json.dumps(records,indent=2)+"\n")
    print([(v["successful_window"],v["windows"]) for v in records.values()])
if __name__=="__main__":main()
