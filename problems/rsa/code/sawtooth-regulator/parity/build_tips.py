"""Locate the consecutive primes whose neighboring products bracket the matched inputs."""
import json
from math import isqrt
from flint import fmpz
from construct import HERE, TARGET

def find_near(start, direction):
    v = start + (1 if start%2==0 and direction==1 else -1 if start%2==0 else 0)
    while not fmpz(v).is_probable_prime():
        v += 2*direction
    return v

def make():
    s = isqrt(TARGET)
    left, right = find_near(s,-1), find_near(s+1,1)
    if TARGET < left*right:
        points=[find_near(left-2,-1),left,right]
    else:
        points=[left,right,find_near(right+2,1)]
    assert points[0]*points[1]<TARGET<points[1]*points[2]
    primes={k:p for k,p in zip("abc",points)}
    divisors = [i for i in range(3,1501,2) if all(i%j for j in range(3,isqrt(i)+1,2))]
    witnesses=[]
    for x in range(points[0]+2,points[2],2):
        if x==points[1]:
            continue
        for p in divisors:
            if x%p==0:
                witnesses.append([x-s,"divisor",p])
                break
        else:
            for a in range(2,501):
                if pow(a,x-1,x)!=1:
                    witnesses.append([x-s,"Fermat",a])
                    break
            else:
                raise ValueError("No compositeness witness")
    (HERE/"tips.json").write_text(json.dumps(dict(primes=primes,witnesses=witnesses),indent=2)+"\n")
    print([p-s for p in points],len(witnesses),flush=True)
if __name__=="__main__":
    make()
