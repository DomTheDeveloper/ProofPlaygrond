"""Plot the measured real harmonic, the exact doubling parabola, and both types of experiment."""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from geometry import fixed_log2
from experiment import read

def draw():
    ink='#172e3b'; teal='#006e71'; blue='#335e91'; rust='#a4472d'; gray='#506874'
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.labelcolor':ink,'xtick.color':gray,
                         'ytick.color':gray,'text.color':ink,'axes.edgecolor':'#b6c7cc','axes.spines.top':False,
                         'axes.spines.right':False,'axes.titleweight':'bold'})
    fig=plt.figure(figsize=(11,8),facecolor='white')
    fig.subplots_adjust(left=.17,right=.96,top=.80,bottom=.175,wspace=.30,hspace=.85)
    gs=fig.add_gridspec(2,2,height_ratios=(1,.97))
    fig.text(.065,.943,'One real harmonic identifies a factor’s side',size=23,weight='bold')
    fig.text(.065,.89,'34 balanced 2,048-bit products  •  First harmonic index 1,023  •  Values rounded to the nearest 1/128',size=11,color=gray)
    key='fresh-05'; N=int(read('fresh-products')[key]); p,q=map(int,read('fresh-answers')[key]); S=1<<1100
    lg=lambda n: fixed_log2(n,1100)/S
    z=(fixed_log2(p,1100)-fixed_log2(q,1100))/S
    t=(math.isqrt(N-1)+1+(1<<1024)-1)//2
    cut=(2*fixed_log2(t,1100)-fixed_log2(N,1100))/S
    f=2046/lg(N)
    val=lambda v: 2-2*np.cos(np.pi*f*v)
    ax=fig.add_subplot(gs[0,0]);ax.set_title('Cutoff and larger factor on the same curve',loc='left',pad=14,fontsize=12)
    x=np.linspace(0,.8,800);ax.plot(x,val(x),color=teal,lw=2.6)
    for point,color,mark in [(cut,rust,'D'),(z,teal,'o')]:
        ax.plot([point,point],[0,val(point)],ls='--',lw=1.05,color=color)
        ax.scatter(point,val(point),color=color,edgecolor='white',marker=mark,s=59,zorder=4)
    ax.annotate('cutoff',xy=(cut,val(cut)),xytext=(.13,1.60),arrowprops={'arrowstyle':'-','color':rust},color=rust,fontsize=9)
    ax.annotate('factor',xy=(z,val(z)),xytext=(.47,.77),arrowprops={'arrowstyle':'-','color':teal},color=teal,fontsize=9)
    ax.set(xlim=(0,.8),ylim=(0,4.02),yticks=[0,1,2,3,4],xticks=[0,.2,.4,.6,.8],xlabel=r'Log factor ratio $z=\log_2(p/q)$',ylabel=r'First reading $D_{1023}$');ax.grid(axis='y',alpha=.15)
    shape=fig.add_subplot(gs[0,1]);shape.set_title('Doubling follows a parabola',loc='left',pad=14,fontsize=12)
    u=np.linspace(0,4,501);shape.plot(u,u*(4-u),color=blue,lw=2.6)
    shape.plot(u,u,ls=':',lw=1,color='#81939a')
    d0=float(val(z));d1=d0*(4-d0);d2=d1*(4-d1)
    shape.plot([d0,d1,d1],[d1,d1,d2],color=teal,lw=1.25,ls='--')
    shape.scatter([d0,d1],[d1,d2],s=54,edgecolors='white',color=teal,zorder=5)
    shape.set(xlim=(0,4),ylim=(0,4.12),xlabel=r'Current reading $D_m$',ylabel=r'Next reading $D_{2m}$',xticks=range(5),yticks=range(5));shape.grid(axis='y',alpha=.15)
    obs=fig.add_subplot(gs[1,:]);obs.set_title('Distance between the rounded reading and the public midpoint threshold',loc='left',pad=15,fontsize=13)
    inputs={c:read(c+'-scalar-results') for c in ['archived','fresh','control']}
    independent={**inputs['archived'],**inputs['fresh']}
    groups=[([abs(v['first']['128']['gap']) for v in independent.values() if v['first']['128']['direction']==d],lab,c) for d,lab,c in [('left',r'Independent, $p<t$  (18)',blue),('right',r'Independent, $p>t$  (12)',teal)]]
    groups.append(([abs(v['first']['128']['gap']) for v in inputs['control'].values()],'Midpoint controls  (4)',rust))
    limit=1/256;obs.set_xscale('log');obs.set_xlim(.00040,2.6);obs.axvspan(.00040,limit,color='#f2eeeb');obs.axvline(limit,color=ink,linestyle='--',lw=1.15)
    for y,(vals,label,color) in enumerate(groups):
        for i,mag in enumerate(sorted(vals)):
            obs.scatter(mag,y+[-.13,0,.13,0][i%4],s=49,color=color,edgecolor='white',linewidth=.75,zorder=4)
    obs.set(ylim=(2.50,-.62),yticks=[0,1,2],yticklabels=[g[1] for g in groups],xticks=[.001,limit,.01,.1,1],xticklabels=['0.001','1/256','0.01','0.1','1'],xlabel='Absolute distance from threshold (logarithmic scale)')
    obs.tick_params(axis='y',length=0,pad=8);obs.spines['left'].set_visible(False);obs.grid(axis='x',alpha=.15)
    fig.text(.065,.083,'Dashed vertical line = maximum rounding error. A point to its right has a certified direction given that reading.',size=9.4,color=gray)
    fig.text(.065,.052,'The 34 spectral readings were computed using the known factors. The separate product-only lattice test recovered all four controls.',size=9.4,color=gray)
    fig.savefig(Path(__file__).parent/'Harmonic-Sign-Map.png',dpi=165,facecolor='white')
    plt.close(fig)

if __name__=='__main__':
    draw()
