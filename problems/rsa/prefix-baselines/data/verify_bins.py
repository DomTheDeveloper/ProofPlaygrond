import numpy as np
from compatible_bins import best_compatible_bins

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

if __name__=="__main__":
    verify_compatible_bins()
