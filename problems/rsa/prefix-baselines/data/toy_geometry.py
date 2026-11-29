"""Compare magnitude-only predictions on independent synthetic 68-bit products."""
from math import isqrt, sqrt
import random
import numpy as np


def best_compatible_bins(s):
    """For ten-bit prefixes choose a compatible pair with maximal continuous hit mass."""
    # Coordinates are the 34-bit factors divided by 2**33. Only product magnitude is used.
    values = np.asarray(s,dtype=float)[:,None]
    root = np.sqrt(values)
    digits = np.arange(512,1024)[None,:]
    left = np.maximum(root, digits / 512)
    right = (digits+1) / 512
    # The derivative of s/u on the ordered interval is at most 1 in absolute value.
    # Thus each active larger-prefix bin overlaps at most two smaller-prefix bins.
    js_low = np.clip(np.floor(512*values/right),512,1023).astype(int)
    js_high = np.clip(np.floor(512*values/left),512,1023).astype(int)
    score = []
    for js in (js_low, js_high):
        q_left = np.maximum(root,512*values/(js+1))
        q_right = np.minimum(2,512*values/js)
        feasible = np.minimum(right,q_right) > np.maximum(left,q_left)
        # Conditional density is proportional to 1/u, so maximizing the endpoint
        # ratio maximizes the log mass of the union, which is a single interval.
        ratio = np.maximum(right,q_right)/np.minimum(left,q_left)
        score.append(np.where(feasible,ratio,0.))
    scores = np.stack(score,axis=1)
    n = scores.shape[0]
    chosen = scores.reshape(n,-1).argmax(axis=1)
    case, index = chosen//512, chosen%512
    assert np.all(scores[np.arange(n),case,index] > 1)
    q_index = np.where(case==0,js_low[np.arange(n),index],js_high[np.arange(n),index])
    return index+512,q_index


def wilson95(hits,n):
    z=1.95996398454
    p=hits/n
    d=1+z*z/n
    mid=(p+z*z/(2*n))/d
    half=z*sqrt((p*(1-p)+z*z/(4*n))/n)/d
    return mid-half,mid+half


def continuous_either_prefix_rate(grid_points):
    """Midpoint quadrature over product size under the uniform continuous factor law."""
    gamma=2*(1-np.log(2))
    total=0.
    for start in range(0,grid_points,256):
        i=np.arange(start,min(grid_points,start+256))
        s=2+2*(i+.5)/grid_points
        ph,qh=best_compatible_bins(s)
        left=np.maximum(np.sqrt(s),np.minimum(ph/512,512*s/(qh+1)))
        right=np.minimum(2,np.maximum((ph+1)/512,512*s/qh))
        total+=np.log(right/left).sum()
    return 4*total/(grid_points*gamma)


def sample_68_bit_geometry(n_cases=120000):
    from sympy import isprime
    sample_rng = random.Random(0x4D24D343)
    baseline_rng = random.Random(0xB07B7E12)
    def draw_prime():
        while True:
            p=(1<<33) | (sample_rng.getrandbits(32)<<1) | 1
            if isprime(p):
                return p
    products, larger, smaller, random_hit = [],[],[],[]
    while len(products)<n_cases:
        a,b=draw_prime(),draw_prime()
        n=a*b
        if n.bit_length()!=68 or a==b:
            continue
        p,q=max(a,b),min(a,b)
        u=baseline_rng.randrange(isqrt(n)+1,1<<34)
        v=n//u
        products.append(n)
        larger.append(p>>24)
        smaller.append(q>>24)
        random_hit.append((u>>24)==(p>>24) or (v>>24)==(q>>24))
    size=np.fromiter((n/(1<<66) for n in products),dtype=float,count=n_cases)
    p10,q10=np.array(larger),np.array(smaller)
    mask=np.empty(n_cases,dtype=bool)
    for i in range(0,n_cases,256):
        sl=slice(i,i+256)
        ph,qh=best_compatible_bins(size[sl])
        # Certify that both chosen prefixes can arise from a single integer point
        # (u, floor(n/u)) on this particular product's discrete size curve.
        for n,large_prefix,small_prefix in zip(products[sl],ph,qh):
            lp,sp=int(large_prefix),int(small_prefix)
            first=max(isqrt(n)+1,lp<<24,n//((sp+1)<<24)+1)
            last=min(((lp+1)<<24)-1,n//(sp<<24))
            assert first<=last
        mask[sl]=(ph==p10[sl])|(qh==q10[sl])
    results=[]
    rand=np.array(random_hit)
    for name,hits in [('random point',rand),('size-selected pair',mask)]:
        count=int(hits.sum())
        low,high=wilson95(count,n_cases)
        print(f'{name}: {count:,}/{n_cases:,} = {count/n_cases:.4%} (95% Wilson interval {low:.4%} to {high:.4%})')
        results.append(count)
    difference=mask.astype(int)-rand.astype(int)
    se=difference.std(ddof=1)/sqrt(n_cases)
    print(f'Paired gain: {100*difference.mean():.4f} percentage points (normal 95% interval {100*(difference.mean()-1.959964*se):.4f} to {100*(difference.mean()+1.959964*se):.4f}).')
    return results


def verify_compatible_bins():
    # Enumerate every possible cell of both prefix families at representative sizes.
    for s in [2.,2.03125,2.35,2.5,2.7,3.,3.6,3.9991]:
        root=s**.5
        limits=np.arange(512,1025)/512
        limits=np.unique(np.concatenate(([root,2],limits[(limits>root)&(limits<2)],
                           (s/limits)[(s/limits>root)&(s/limits<2)])))
        best=1.
        winners=set()
        for a,b in zip(limits[:-1],limits[1:]):
            u=(a+b)/2
            pi=int(512*u)
            qi=int(512*s/u)
            a1,b1=max(root,pi/512),min(2,(pi+1)/512)
            a2,b2=max(root,512*s/(qi+1)),min(2,512*s/qi)
            ratio=max(b1,b2)/min(a1,a2)
            if ratio>best+1e-14:
                best=ratio
                winners={(pi,qi)}
            elif ratio>=best-1e-14:
                winners.add((pi,qi))
        pi,qi=best_compatible_bins([s])
        assert (pi[0],qi[0]) in winners
    print('Exhaustive continuous interval check passed at eight product sizes.')


def check_2048_either_prefix(blocks):
    """Score the same ten-bit geometry on labeled synthetic 2,048-bit products."""
    from itertools import combinations
    from threadpoolctl import threadpool_limits
    rng=random.Random(0x8DE32E42)
    counts=[]
    for primes in blocks:
        sizes,large,small,chance=[],[],[],[]
        for a,b in combinations(primes,2):
            n=a*b
            if n.bit_length()!=2048:
                continue
            p,q=max(a,b),min(a,b)
            sizes.append(n/(1<<2046))
            large.append(p>>1014)
            small.append(q>>1014)
            u=rng.randrange(isqrt(n)+1,1<<1024)
            v=n//u
            chance.append((u>>1014)==(p>>1014) or (v>>1014)==(q>>1014))
        ph,qh=best_compatible_bins(sizes)
        selected=(ph==large)|(qh==small)
        counts.append((len(sizes),sum(chance),int(selected.sum())))
    counts=np.asarray(counts)
    total=counts.sum(axis=0)
    m=len(blocks)
    boot_rng=np.random.default_rng(0x9FB523)
    weights=boot_rng.multinomial(m,np.full(m,1/m),size=5000)
    with threadpool_limits(limits=2):
        draws=weights@counts
    for j,title in [(1,'random point'),(2,'size-selected pair')]:
        lo,hi=np.quantile(draws[:,j]/draws[:,0],[.025,.975])
        print(f'{title}: {total[j]:,}/{total[0]:,} = {total[j]/total[0]:.4%} (95% block-bootstrap interval {lo:.4%} to {hi:.4%}).')
    lo,hi=np.quantile((draws[:,2]-draws[:,1])/draws[:,0],[.025,.975])
    print(f'Paired gain: {100*(total[2]-total[1])/total[0]:.4f} percentage points (95% block-bootstrap interval {100*lo:.4f} to {100*hi:.4f}).')
    return total
