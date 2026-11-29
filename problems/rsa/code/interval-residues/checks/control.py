"""Generate a balanced positive control at the irrational reflection center."""
from pathlib import Path
from math import gcd, isqrt
import sys, json
from flint import fmpz
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from public import split_boundary


def main():
    n = 2048
    for i in range(100000):
        # This seed differs from the previous linear-family control.
        p = 1 + (5 * 2 ** 421 + 1000001 + 2*i) * 2 ** 600
        if not fmpz(p).is_probable_prime():
            continue
        base = next((x for x in range(2, 100) if pow(x, (p-1)//2, p) == p-1), None)
        if base is None:
            continue
        target = 27*p - isqrt(2*(18*p)**2) - 1
        for gap in range(3, n):
            q = target - gap
            if q % 2 == 0 or not fmpz(q).is_probable_prime():
                continue
            N = p*q
            A, B = isqrt(N), isqrt(2*N)
            h = 3*p-A-B-1
            if not (1<=h<=n and N.bit_length()==n):
                continue
            assert p.bit_length()==q.bit_length()==1024 and p<q<2*p
            assert gcd(N,A+B+h+1)==p
            # FLINT's is_prime runs its rigorous primality decision procedure.
            print("constructed",N.bit_length(),"threshold",h,"offset",gap,"checking q primality",flush=True)
            assert fmpz(q).is_prime()
            hits=split_boundary(N)
            assert hits.get("reflection") and N%hits["reflection"][1]==0
            data=dict(N=str(N),p=str(p),q=str(q),proth_base=base,q_is_prime=True,
                      rounded_target=str(target),gap=gap,h=h,hits=hits)
            (ROOT/"checks/structured.json").write_text(json.dumps(data,indent=2)+"\n")
            print("verified",h,"prime and q check complete",flush=True)
            return
    raise AssertionError("no positive control in the search window")


if __name__=="__main__":
    main()
