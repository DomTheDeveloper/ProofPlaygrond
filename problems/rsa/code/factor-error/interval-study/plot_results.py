"""Draw the weighted-sum example and the measured coverage of the three policies."""
import json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter
import numpy as np

here=Path(__file__).resolve().parent
results=json.loads((here/'allocation.json').read_text())
fig,(left,right)=plt.subplots(1,2,figsize=(10.8,4.6),layout='constrained',width_ratios=(1.23,1))
fig.suptitle('Exact integer tests around a factor estimate',fontsize=16,weight='semibold',x=.055,ha='left')
x=np.linspace(180,203,450)
left.plot(x,6*x+5*43811/x,color='#17556e',lw=2.3)
left.axhline(2293,color='#b04a21',ls='--',lw=1.2)
left.scatter([193],[2293],s=50,c='#b04a21',zorder=4)
left.scatter([2270/12],[2293],s=48,facecolors='white',edgecolors='#b04a21',zorder=4)
left.annotate('p = 193',(193,2293),xytext=(195,2294.6),arrowprops={'arrowstyle':'-','color':'#777777'},fontsize=10)
left.annotate('Noninteger root',(2270/12,2293),xytext=(180.4,2294.1),arrowprops={'arrowstyle':'-','color':'#777777'},fontsize=9)
left.set(xlabel='Candidate smaller factor x',ylabel='Weighted sum  6x + 5N/x',title='One integer level for N = 43,811')
left.yaxis.set_major_formatter(ScalarFormatter(useOffset=False))
keys=['plain_equal','sieved_equal','sieved_allocated']
values=[results[k]['odd_positions']/10**157 for k in keys]
right.barh(range(3),values,color=['#a8bcc4','#52849a','#17556e'],height=.55)
for i,v in enumerate(values): right.text(v+.10,i,f'{v:.2f}',va='center',fontsize=10)
right.set(yticks=range(3),yticklabels=['Equal checks','With residue sieve','With sieve + allocation'],xlim=(0,8.5),xlabel=r'Odd positions certified empty ($10^{157}$)',title='65,536 square tests on #21')
right.invert_yaxis()
for ax in (left,right):
    ax.spines[['top','right']].set_visible(False)
    ax.grid(axis='y' if ax is left else 'x',alpha=.13)
fig.savefig(here/'factor-band-results.png',dpi=160,bbox_inches='tight')
