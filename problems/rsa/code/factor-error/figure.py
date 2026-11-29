from pathlib import Path
from math import log,sqrt
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from cases import cases

B=1<<1024
xy=[]
for i in range(4,8):
    for row in Path(f'data-1024-{i}.txt').read_text().splitlines():
        n,p=(int(x,16) for x in row.split())
        s=n/(B*B)
        t=log((p*B)/n)/(-log(s)/2)
        xy.append((s,t))
x,y=np.array(xy).T
fig,(a,b)=plt.subplots(1,2,figsize=(10,4.35),width_ratios=[1.5,1],layout='constrained')
a.scatter(x,y,s=10,c='#19627d',alpha=.48,edgecolors='none')
a.axhline(.5,color='#343a40',linewidth=.9,linestyle='--')
for j,(p,q) in enumerate(cases,19):
    s=p*q/(B*B)
    t=log(B/q)/(-log(s)/2)
    a.scatter(s,t,marker='D',c='#b44613',s=55,zorder=5,edgecolors='white')
    a.annotate(f'#{j}',(s,t),xytext=(7,4),textcoords='offset points',fontsize=9,weight='bold')
a.set(xlabel=r'Product size $N/2^{2048}$',ylabel=r'Position $T$ within the factor band',title='Where the smaller factor lands',xlim=(.49,1.01),ylim=(-.02,1.02))
counts=np.histogram(y,bins=np.linspace(0,1,5))[0]
b.bar(np.arange(4),counts,color='#19627d',width=.64)
for i,c in enumerate(counts): b.text(i,c+5,str(c),ha='center',fontsize=10)
b.axhline(250,color='#343a40',linestyle='--',linewidth=.9)
b.set(xticks=range(4),xticklabels=['1st','2nd','3rd','4th'],ylabel='Held-out products',xlabel='Quarter of the log-factor band',title='1,000 fresh 2,048-bit products',ylim=(0,310))
for axis in (a,b):
    axis.spines[['top','right']].set_visible(False)
    axis.grid(axis='y',alpha=.12)
fig.savefig('error-shape.png',dpi=170,bbox_inches='tight')
