"""One-column vector figures; the dense work scatter alone is rasterized."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
import numpy as np

from .catalogue import FAST, OPEN, SLOW, UNKNOWN

BLUE, ORANGE, GREEN, PURPLE, GREY = "#0072B2", "#D55E00", "#007C61", "#9B4F81", "#59636B"
CLASSES = {FAST:(BLUE,"o"), OPEN:(ORANGE,"s"), SLOW:(PURPLE,"^"), UNKNOWN:(GREY,"D")}
META = {"Creator":"Prime-Pair Function Map", "CreationDate":None, "ModDate":None}
plt.rcParams.update({"font.size":8, "axes.labelsize":8.5, "xtick.labelsize":7.5,
                     "ytick.labelsize":7.5, "legend.fontsize":7, "font.family":"DejaVu Sans",
                     "axes.spines.top":False, "axes.spines.right":False,
                     "axes.linewidth":0.65, "pdf.fonttype":42, "axes.axisbelow":True})


def read(out, filename):
    with (out/filename).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def save(fig, folder, name):
    fig.savefig(folder/(name+".pdf"), metadata=META, dpi=230)
    plt.close(fig)


def class_key():
    handles = [Line2D([],[],linestyle="none",color=c,marker=m,markersize=4.5,
                      label=("no known fast" if key==OPEN else key)) for key,(c,m) in CLASSES.items()]
    handles.append(Line2D([],[],linestyle="none",color="black",marker="*",markersize=7,label="from N"))
    return handles


def information(panel, folder):
    ordered = sorted(panel, key=lambda r:(r["info_retained_pct"],r["id"]))
    fig, ax = plt.subplots(figsize=(3.38,2.35))
    fig.subplots_adjust(left=.16,right=.97,top=.79,bottom=.23)
    for k, row in enumerate(ordered, 1):
        color, shape = CLASSES[row["inversion"]]
        ax.scatter(k, row["info_retained_pct"], s=25 if row["from_N_alone"] else 10,
                   marker="*" if row["from_N_alone"] else shape,
                   color=color, linewidths=.32, edgecolors="black", zorder=3)
    ax.set(xlabel="Function rank by retained information",ylabel="Retained (%)",
           xlim=(-1,103),ylim=(-4,105),xticks=[1,25,50,75,100],yticks=[0,25,50,75,100])
    ax.grid(axis="y", color="#dedede",linewidth=.5)
    fig.legend(handles=class_key(),ncol=3,loc="upper center",frameon=False,
               columnspacing=.9,handletextpad=.15,borderaxespad=.15)
    save(fig,folder,"information-ranked")

    # The complete name key stays readable at 3.38 inches wide.
    with PdfPages(folder/"information-labelled.pdf",metadata=META) as pdf:
        for page in range(4):
            group=ordered[25*page:25*(page+1)]
            fig, ax=plt.subplots(figsize=(3.38,5.95))
            fig.subplots_adjust(left=.50,right=.96,top=.86,bottom=.09)
            for i,r in enumerate(group):
                c,m=CLASSES[r["inversion"]]
                y=r["info_retained_pct"]
                ax.plot([0,y],[i,i],color="#dadde0",linewidth=.7)
                ax.scatter(y,i,color=c,marker="*" if r["from_N_alone"] else m,
                           s=42 if r["from_N_alone"] else 17,edgecolor="#282828",linewidth=.35,zorder=3)
            ax.set(yticks=np.arange(len(group)),yticklabels=[r["id"]+"  "+r["formula"] for r in group],
                   xlabel="Information retained (%)",xlim=(-3,103),xticks=[0,25,50,75,100])
            ax.tick_params(axis="y",labelsize=6.4,length=0,pad=3)
            ax.invert_yaxis()
            ax.grid(axis="x",linewidth=.45,color="#dedede")
            fig.suptitle(f"Ranks {25*page+1}–{25*(page+1)} of 100",x=.06,y=.985,ha="left",fontsize=10)
            fig.legend(handles=class_key(),ncol=3,loc="upper center",bbox_to_anchor=(.5,.947),
                       frameon=False,columnspacing=.9,handletextpad=.2)
            pdf.savefig(fig)
            plt.close(fig)


def grid_figure(grid, folder):
    fig,ax=plt.subplots(figsize=(3.38,2.24))
    fig.subplots_adjust(left=.29,right=.98,top=.77,bottom=.13)
    ax.set(xlim=(0,2),ylim=(0,2))
    ax.axis("off")
    cells = [(0,1,"pair_fast"),(1,1,"pair_other"),(0,0,"public_fast"),(1,0,"public_other")]
    for x,y,key in cells:
        focus=key=="public_fast"
        ax.add_patch(Rectangle((x+.014,y+.027),.972,.946,facecolor="#E1F0EB" if focus else "#EFF2F4",
                               edgecolor=GREEN if focus else "#B3BCC1",linewidth=1.15 if focus else .65))
        ax.text(x+.5,y+(.60 if focus else .50),str(grid[key]),ha="center",va="center",
                fontsize=17,fontweight="bold",color=GREEN if focus else "#202B32")
        if focus:
            ax.text(.5,.25,"open problem",ha="center",va="center",fontsize=7,color=GREEN)
    for x,label in [(.5,"Fast inverse"),(1.5,"Other tag")]:
        ax.text(x,2.14,label,ha="center",fontsize=8)
    for y,label in [(1.5,"Uses p, q"),(.5,"From N")]:
        ax.text(-.06,y,label,ha="right",va="center",fontsize=8.3)
    save(fig,folder,"lossless-grid")


def steps_and_work(out, stats, folder):
    distances=read(out,"first-300.csv")
    n=[int(r["N"]) for r in distances]
    fig,ax=plt.subplots(figsize=(3.38,2.23))
    fig.subplots_adjust(left=.15,bottom=.23,right=.97,top=.94)
    for key,shift,c,m,label in [("steps_p",.08,ORANGE,"^","larger p"),("steps_q",-.08,BLUE,"o","smaller q")]:
        ax.scatter(n,[int(r[key])+shift for r in distances],s=7,c=c,marker=m,alpha=.64,
                   edgecolors="none",label=label)
    ax.set(xlabel="Product N",ylabel="Minimum steps",yticks=range(0,11,2),ylim=(0,11))
    ax.legend(loc="upper left",frameon=False,ncol=2,columnspacing=.6,handletextpad=.15)
    ax.grid(axis="y",color="#dedede",linewidth=.45)
    save(fig,folder,"minimum-steps")

    rows=read(out,"blind-work.csv")
    n=np.array([int(r["N"]) for r in rows])
    w=np.array([int(r["popped"]) for r in rows])
    graph=stats["graph"]
    t=np.geomspace(n.min(),n.max(),160)
    slope,intercept=graph["work_exponent"],graph["log_intercept"]
    center=np.exp(np.log(n).mean())
    scale=np.exp(intercept)*center**(slope-.5)
    fig,ax=plt.subplots(figsize=(3.38,2.45))
    fig.subplots_adjust(left=.17,bottom=.22,right=.98,top=.96)
    ax.scatter(n,w,s=2.0,color="#576C7A",alpha=.14,edgecolors="none",rasterized=True)
    ax.plot(t,scale*np.sqrt(t),color=ORANGE,ls="--",lw=1.3,label="square-root reference")
    ax.plot(t,np.exp(intercept)*t**slope,color=BLUE,lw=1.4,label=f"fitted exponent {slope:.3f}")
    ax.set(xscale="log",yscale="log",xlabel="Product N (log scale)",ylabel="Vertices popped (log scale)")
    ax.legend(frameon=False,loc="upper left",borderpad=.1,handlelength=1.8)
    save(fig,folder,"blind-work")


def families_and_balance(out, stats, folder):
    groups=[[],[],[]]
    for r in read(out,"shortest-routes.csv"):
        q=int(r["q"])
        groups[min(q-2,2)].append(r)
    fig,(top,bottom)=plt.subplots(2,1,figsize=(3.38,3.95),gridspec_kw={"height_ratios":[1,1.25]})
    fig.subplots_adjust(left=.20,right=.96,top=.94,bottom=.12,hspace=1.05)
    for i,(label,color,hatch) in enumerate([("all",BLUE,None),("some",ORANGE,"////"),("none","#DAE0E3",None)]):
        for y,group in enumerate(groups):
            flags=[0 if int(r["with_anchor"])==int(r["words"]) else 1 if int(r["with_anchor"]) else 2 for r in group]
            count=flags.count(i)
            top.barh(y,count,left=sum(x<i for x in flags),height=.56,color=color,
                     edgecolor="#5d676b",hatch=hatch,linewidth=.35,label=label if y==0 else "")
            if i==2:
                top.text(len(group)+10,y,str(len(group)),va="center",fontsize=7)
    top.set(yticks=[0,1,2],yticklabels=["q = 2","q = 3","q ≥ 5"],xlim=(0,835),xticks=[0,200,400,600,800],
            xlabel="Products with N ≤ 5,000")
    top.invert_yaxis()
    top.legend(ncol=3,frameon=False,bbox_to_anchor=(0,1.06),loc="lower left",borderpad=0,
               borderaxespad=0,handlelength=1.2,columnspacing=1)
    bands=stats["graph"]["balance_bins"]
    mids=[(r["low_pct"]+r["high_pct"])/2 for r in bands]
    bottom.plot(mids,[r["mean_steps"] for r in bands],color=GREEN,marker="o",lw=1.5,markersize=4)
    bottom.set(xlabel="Deficit below √N (%)",ylabel="Mean min. steps",xlim=(0,30),
               xticks=[0,5,10,15,20,25,30],ylim=(6.5,8.05),yticks=[6.5,7,7.5,8])
    bottom.grid(axis="y",linewidth=.45,color="#dedede")
    save(fig,folder,"routes-and-balance")


def draw(panel, stats, out: Path):
    folder=out/"figures"
    folder.mkdir(exist_ok=True)
    information(panel,folder)
    grid_figure(stats["grid"],folder)
    steps_and_work(out,stats,folder)
    families_and_balance(out,stats,folder)


def sum_geometry(pairs, folder):
    """Public square root and labelled prime sum with the analytic envelope."""
    p, q = np.array(pairs).T
    n = p*q
    select = n < 2_000_000
    x = np.sqrt(n[select])
    y = (p+q)[select]
    fig, ax = plt.subplots(figsize=(3.38, 2.43))
    fig.subplots_adjust(left=.18, right=.97, bottom=.22, top=.96)
    ax.scatter(x, y-2*x, c=GREY, s=2, alpha=.12, edgecolors="none", rasterized=True)
    ends = np.array([0., x.max()])
    ax.plot(ends, np.zeros(2), color=BLUE, lw=1.2, label="equal-factor limit")
    ax.plot(ends, (3/np.sqrt(2)-2)*ends, ls="--", color=ORANGE, lw=1.2, label="2:1 limit")
    ax.axvline(1000, color=GREEN, lw=1, ls=":", label="train / test cut")
    ax.set(xlabel="Public coordinate √N", ylabel="Sum excess  p + q − 2√N",
           xlim=(0, 1430), ylim=(-5, 180))
    ax.legend(frameon=False, loc="upper left", borderpad=0, handlelength=1.4)
    save(fig, folder, "sum-geometry")
