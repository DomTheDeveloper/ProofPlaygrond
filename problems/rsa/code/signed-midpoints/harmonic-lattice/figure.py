"""Build the research figure from the saved numeric observations."""
from pathlib import Path
import math
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from geometry import fixed_log2
from experiment import read


def draw():
    ink='#172c3b'; teal='#006e71'; blue='#315e92'; rust='#aa4930'; light='#e4eef2'; gray='#59717c'
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.labelcolor':ink,
                        'xtick.color':gray,'ytick.color':gray,'text.color':ink,'axes.edgecolor':'#b6c7cc',
                        'axes.spines.top':False,'axes.spines.right':False,'axes.titleweight':'bold'})
    fig=plt.figure(figsize=(11,8),facecolor='white')
    fig.subplots_adjust(left=.17,right=.96,top=.805,bottom=.17,wspace=.23,hspace=.80)
    gs=fig.add_gridspec(2,2,height_ratios=(1.04,1))
    fig.text(.07,.952,'The sawtooth direction in one spectral reading',size=23,weight='bold')
    fig.text(.07,.906,'A single cosine compares the larger factor with a row cutoff. Doubled frequencies encode the ratio in Gray code.',size=11,color=gray)
    ax=fig.add_subplot(gs[0,0]); ax.set_title('One frequency orders the rows',loc='left',pad=15,fontsize=13)
    x=np.linspace(0,1,1501); ax.plot(x,np.cos(np.pi*x),color=teal,linewidth=2.4)
    key='fresh-05'; N=int(read('fresh-products')[key]); p,q=map(int,read('fresh-answers')[key]); prec=1100
    z=(fixed_log2(p,prec)-fixed_log2(q,prec))/(1<<prec)
    t=(math.isqrt(N-1)+1+(1<<1024)-1)//2
    cut=(2*fixed_log2(t,prec)-fixed_log2(N,prec))/(1<<prec)
    for point,color,marker in [(cut,rust,'D'),(z,teal,'o')]:
        ax.plot([point,point],[-1.07,math.cos(math.pi*point)],color=color,lw=1,ls='--',alpha=.8)
        ax.scatter(point,math.cos(math.pi*point),s=55,marker=marker,color=color,edgecolor='white',zorder=4)
    ax.annotate('cutoff',xy=(cut,math.cos(math.pi*cut)),xytext=(.18,.39),color=rust,fontsize=9,arrowprops={'arrowstyle':'-','color':rust})
    ax.annotate('larger factor',xy=(z,math.cos(math.pi*z)),xytext=(.51,.55),color=teal,fontsize=9,arrowprops={'arrowstyle':'-','color':teal})
    ax.set(xlim=(0,1),ylim=(-1.07,1.07),xlabel=r'Log factor ratio $z=\log_2(p/q)$',ylabel=r'$\cos(\pi z)$',yticks=[-1,0,1],xticks=[0,.25,.5,.75,1]);ax.grid(axis='y',alpha=.15)
    gr=fig.add_subplot(gs[0,1]);gr.set_title('Signs at doubled frequencies',loc='left',pad=15,fontsize=13)
    for j in range(5):
        freq=2**j
        edges=[0]+[(2*i+1)/(2*freq) for i in range(freq)]+[1]
        for a,b in zip(edges,edges[1:]):
            negative=math.cos(math.pi*freq*(a+b)/2)<0
            gr.barh(j,b-a,left=a,height=.84,color=blue if negative else light,edgecolor='none')
    gr.axvline(z,color=teal,lw=1.6,ls='--');gr.set(xlim=(0,1),ylim=(4.6,-.55),xlabel='Log factor ratio',yticks=range(5),yticklabels=['1×','2×','4×','8×','16×'],xticks=[0,.25,.5,.75,1]);gr.spines['left'].set_visible(False);gr.tick_params(axis='y',length=0)
    gr.text(.01,-.36,'Pale = positive (0)     Blue = negative (1)',fontsize=9,color=gray,transform=gr.transAxes)
    obs=fig.add_subplot(gs[1,:]); obs.set_title('Measured distance from the first cutoff, compared with the error allowance',loc='left',pad=15,fontsize=13)
    independent={**read('archived-one-reading'),**read('fresh-one-reading')}; controls=read('control-one-reading')
    groups=[([abs(e['arithmetic']['difference_at_center']) for e in independent.values() if e['arithmetic']['direction']==d],lab,c) for d,lab,c in [('left',r'Independent, $p<t$  (18)',blue),('right',r'Independent, $p>t$  (12)',teal)]]
    groups.append(([abs(e['arithmetic']['difference_at_center']) for e in controls.values()],'Midpoint controls  (4)',rust))
    obs.set_xscale('log');obs.set_xlim(.0008,1.15);obs.axvspan(.0008,1/125,color='#f2eeeb');obs.axvline(1/125,color=ink,linestyle='--',lw=1.1)
    for y,(vals,label,c) in enumerate(groups):
        offsets=[-.13,0,.13,0]
        for i,mag in enumerate(sorted(vals)):
            obs.scatter(mag,y+offsets[i%4],s=46,color=c,edgecolor='white',linewidth=.7,zorder=4)
    obs.set(ylim=(2.52,-.59),yticks=[0,1,2],yticklabels=[g[1] for g in groups],xlabel=r'Absolute difference $|\widehat C_1-\cos(\pi z_t)|$  (logarithmic scale)',xticks=[.001,.008,.1,1],xticklabels=['0.001','0.008','0.1','1']);obs.tick_params(axis='y',length=0,pad=8);obs.spines['left'].set_visible(False);obs.grid(axis='x',alpha=.16)
    fig.text(.07,.07,'All 34 products have 2,048 bits. The complex readings in this figure were computed from the known factors and rounded to 1/64 per component.',size=9.1,color=gray)
    fig.text(.07,.047,'The lattice test reported in the accompanying study used the products alone.',size=9.1,color=gray)
    fig.savefig(Path(__file__).parent/'Dyadic-Gray-Map.png',dpi=165,facecolor='white');plt.close(fig)


if __name__=='__main__':
    draw()
