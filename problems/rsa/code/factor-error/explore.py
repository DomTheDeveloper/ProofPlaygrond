from math import isqrt, log, sqrt
from pathlib import Path
import numpy as np
from scipy.stats import binomtest, kstest
from sklearn.ensemble import HistGradientBoostingClassifier, ExtraTreesClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from threadpoolctl import threadpool_limits

def features(n,b):
    B=1<<b
    root=isqrt(n)
    g=isqrt(isqrt((n**3) >> (2*b)))
    lo=(n+B-2)//(B-1)
    vals=[n/(B*B), (n-root**2)/(2*root+1)]
    for k in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,251,257,997,65521]:
        vals.append((n%k)/k)
    for shift in (0,8,16,32,64,b//4,b//2,b,3*b//2,2*b-16):
        vals.append(((n>>shift)&255)/255)
    for x in ((lo+g)//2,g,(root+g)//2):
        for offset in (-2,0,2):
            v=x+offset
            vals.append((n%v)/v)
        a=(x+n//x)//2
        d=max(0,a*a-n)
        h=isqrt(d)
        vals.append((d-h*h)/(2*h+1))
    u,v,a=0,1,root
    for _ in range(8):
        u=v*a-u
        v=(n-u*u)//v
        a=(root+u)//v
        vals.append(log(1+a))
    return vals

def read(b,i):
    B=1<<b
    for row in Path(f'data-{b}-{i}.txt').read_text().splitlines():
        n,p=(int(x,16) for x in row.split())
        ratio=n/(B*B)
        t=log((p*B)/n)/(-log(ratio)/2)
        yield features(n,b), int((p**4 << (2*b))> n**3), t

def run(b):
    def get(ids):
        X,y,t=zip(*(row for i in ids for row in read(b,i)))
        return np.array(X),np.array(y),np.array(t)
    X,y,t=get(range(4))
    V,w,s=get(range(4,8))
    print('bits',b,'train',len(X),'test',len(V),'above exact midpoint',w.sum(),'quartiles',np.histogram(s,bins=[0,.25,.5,.75,1])[0], 'KS',kstest(s,'uniform'),flush=True)
    learners=[('logistic',make_pipeline(StandardScaler(),LogisticRegression(C=.05,max_iter=400))),
              ('tree boosting',HistGradientBoostingClassifier(max_iter=65,learning_rate=.06,max_leaf_nodes=8,random_state=28)),
              ('extra trees',ExtraTreesClassifier(n_estimators=192,max_depth=7,min_samples_leaf=8,n_jobs=3,random_state=28))]
    for name,clf in learners:
        clf.fit(X,y)
        hits=np.count_nonzero(clf.predict(V)==w)
        print(name,hits,binomtest(hits,len(w)).proportion_ci(),flush=True)
    print('feature count',X.shape[1])
if __name__=='__main__':
    import sys
    with threadpool_limits(limits=1):
        run(int(sys.argv[1]))
