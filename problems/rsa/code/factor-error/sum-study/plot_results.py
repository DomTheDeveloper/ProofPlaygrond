"""Draw the factor-error shape and blind exact recovery across product sizes."""
import json
from math import log,sqrt
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt
import numpy as np

here=Path(__file__).resolve().parent
case=json.loads((here.parent/'interval-study'/'cases.json').read_text())
x_n=int(case['21']['N'])/(1<<2048)
u_max=-log(x_n)/2
fraction=np.linspace(0,1,301)
h_fraction=(np.sinh(fraction*u_max/2)/np.sinh(u_max/2))**2
fig,(a,b)=plt.subplots(1,2,figsize=(11,4.6),layout='constrained',gridspec_kw={'width_ratios':(1,1.35)})
a.plot(fraction,h_fraction,color='#236a82',lw=2.6)
mid=(np.sinh(u_max/4)/np.sinh(u_max/2))**2
a.plot([.5,.5,0],[0,mid,mid],ls='--',lw=1.15,color='#ac4d25')
a.scatter([.5],[mid],color='#ac4d25',zorder=3)
a.annotate('Midpoint split',(.5,mid),xytext=(.18,.46),arrowprops={'arrowstyle':'-','color':'#777'},fontsize=10)
a.set(xlim=(0,1),ylim=(0,1.04),xlabel='Fraction of log-factor band from √N',
      ylabel='Fraction of half-sum interval',title='How far the search must reach on #21')
rows=[r for r in json.loads((here/'coverage_model.json').read_text()) if r['bits']<=144]
size=[r['bits'] for r in rows]
actual=[100*r['actual_pairs']/r['n'] for r in rows]
model=[100*r['expected_pairs']/r['n'] for r in rows]
ex_sizes=[96,104,112,120,128]
extended=[]
for bits in ex_sizes:
    r=json.loads((here/'data'/f'fresh-{bits}-extended-1048576.json').read_text())
    extended.append(100*r['exact']/r['count'])
b.plot(size,model,color='#99631f',lw=1.8,ls='--',label='Model forecast, 65,536 entries')
b.scatter(size,actual,color='#235e79',s=43,zorder=4,label='Measured, 65,536 entries')
b.plot(ex_sizes,extended,color='#287554',lw=2,marker='D',ms=5,label='Measured, 1,048,576 total entries')
b.set(xlabel='Product size (bits)',ylabel='Exact factor pairs recovered (%)',
      title='Independent, full-width prime products',ylim=(-4,105),xticks=size)
b.legend(frameon=False,loc='upper center',bbox_to_anchor=(.5,-.17),fontsize=9)
for ax in (a,b):
    ax.grid(axis='y',alpha=.16)
    ax.spines[['top','right']].set_visible(False)
fig.savefig(here/'recovery-and-error.png',dpi=170,bbox_inches='tight')
