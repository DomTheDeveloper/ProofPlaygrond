"""Single-process timing of the identical midpoint test for every published product."""
from math import isqrt
from time import perf_counter,process_time
from experiment import read,save
from higher_lattice import certificate


def main():
    out={}
    for key,raw in read('window-cohort').items():
        n=int(raw);t=(isqrt(n-1)+1+(1<<1024)-1)//2
        start=perf_counter(); cpu=process_time()
        polys,found=certificate(n,t,1<<408,m=2)
        out[key]={'cpu_seconds':process_time()-cpu,'wall_seconds':perf_counter()-start,
                  'polynomial_count':len(polys),'factor_found':bool(found)}
    save('midpoint-timings',out)


if __name__=='__main__':
    main()
