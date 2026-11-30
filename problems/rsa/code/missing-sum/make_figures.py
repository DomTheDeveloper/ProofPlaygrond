"""Reproduce the vector illustrations in The Missing Sum (no external data)."""
from pathlib import Path
import math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parents[2] / 'papers' / 'missing-sum' / 'figures'
OUT.mkdir(parents=True, exist_ok=True)
NAVY, TEAL, GOLD, GRAY = '#142C42', '#007F83', '#CC8030', '#72808C'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                     'axes.spines.top':False,'axes.spines.right':False,
                     'axes.edgecolor':'#CFD7DC','text.color':NAVY,
                     'axes.labelcolor':NAVY,'xtick.color':GRAY,'ytick.color':GRAY,
                     'pdf.fonttype':42})

fig,ax=plt.subplots(figsize=(7.2,4.25))
x=np.linspace(.32,3.25,700)
for s in (2.05,2.225,2.6,3.1):
    y=s-x
    ax.plot(x,np.where(y>.28,y,np.nan),color=GOLD,alpha=.9 if s==2.225 else .22,
            lw=2 if s==2.225 else 1)
ax.plot(x,1/x,color=TEAL,lw=2.7)
ax.scatter([1.6,.625],[.625,1.6],s=64,color=GOLD,zorder=5,edgecolor='white',linewidth=1)
ax.annotate('the factor pair', (1.6,.625), xytext=(2.05,.85),color=NAVY,
            arrowprops={'arrowstyle':'-','color':GRAY},fontsize=10)
ax.text(2.55,.45,r'$xy=1$',color=TEAL,fontsize=15)
ax.text(.55,2.35,r'$x+y=s/\sqrt{N}$',color=GOLD,fontsize=14)
ax.set(xlim=(.25,3.3),ylim=(.25,3.25),xlabel=r'$x=p/\sqrt{N}$',ylabel=r'$y=q/\sqrt{N}$')
ax.grid(alpha=.13)
fig.tight_layout()
fig.savefig(OUT/'cover.pdf',transparent=True)
plt.close(fig)

N=10403
primes=(3,5,7,11,13,17,19)
fig,ax=plt.subplots(figsize=(7,3.2))
for row,l in enumerate(primes):
    squares={x*x%l for x in range(l)}
    for s in range(l):
        ok=(s*s-4*N)%l in squares
        ax.scatter(s,row,s=95,color=TEAL if ok else '#E5EAED',marker='s')
    true=204%l
    ax.scatter(true,row,s=120,facecolor='none',edgecolor=GOLD,linewidth=1.9,marker='s')
ax.set_yticks(range(len(primes)),[str(p) for p in primes])
ax.set_xticks(range(0,20))
ax.set(xlabel='Candidate sum residue',ylabel='Prime modulus',xlim=(-.6,19.5),ylim=(-.65,len(primes)-.25))
ax.invert_yaxis()
ax.set_title('Public constraints on the sum for N = 10,403',loc='left',fontweight='bold',pad=12)
fig.tight_layout()
fig.savefig(OUT/'residues.pdf')
plt.close(fig)

fig,axs=plt.subplots(1,2,figsize=(7,2.8))
ratio=np.linspace(1.001,2,500)
axs[0].plot(ratio,ratio/(ratio-1),color=TEAL,lw=2)
axs[0].set(yscale='log',xlabel=r'Factor ratio $p/q$',ylabel=r'Amplification $p/(p-q)$')
axs[0].grid(alpha=.15)
axs[1].plot(ratio,(np.sqrt(ratio)+1/np.sqrt(ratio))/2-1,color=GOLD,lw=2)
axs[1].set(xlabel=r'Factor ratio $p/q$',ylabel=r'Fermat distance / $\sqrt{N}$')
axs[1].grid(alpha=.15)
fig.tight_layout(w_pad=2.5)
fig.savefig(OUT/'conditioning.pdf')
plt.close(fig)
print(f'Wrote 3 vector PDF figures to {OUT}')
