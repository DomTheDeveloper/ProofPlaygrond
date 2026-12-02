"""Rebuild the series figures from archived counts and explicit finite examples."""
from pathlib import Path
from collections import Counter
from itertools import product, combinations
import json, csv, math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

R=Path(__file__).resolve().parent
TEAL, RUST, BLUE="#126865","#a3482c","#2d5681"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"axes.spines.top":False,"axes.spines.right":False})
def records(slug,name):
    with (R/slug/"data"/name).open() as f:
        return list(csv.DictReader(f)) if name.endswith(".csv") else json.load(f)
def axes(slug,name,draw,three=False):
    fig=plt.figure(figsize=(7,3.8),layout="constrained")
    ax=fig.add_subplot(111,projection="3d" if three else None)
    draw(ax)
    fig.savefig(R/slug/"figures"/(name+".png"),dpi=170)
    plt.close(fig)
def products(ax):
    primes=[2,3,5,7,11,13,17,19,23]
    x=[];y=[];ends=[]
    for j,p in enumerate(primes[1:],1):
        for q in primes[:j]:x.append(len(x)+1);y.append(p*q)
        ends.append(len(x)-1)
    ax.plot(x,y,color=TEAL);ax.scatter([x[i] for i in ends],[y[i] for i in ends],color=RUST,zorder=3)
    ax.set(xlabel="One-based index",ylabel="Product")
def row_decay(ax):
    d=records("sawtooth","finite-row-counts.csv");x=[int(r["teeth"]) for r in d]
    for f,label,c in [("best_exact_row","Best row guess",TEAL),("exact_row_upper_bound","Proved counting bound",RUST)]:
        ax.plot(x,[100*int(r[f])/int(r["pairs"]) for r in d],"o-",label=label,color=c)
    ax.set(xscale="log",yscale="log",xlabel="Rows in the complete triangle",ylabel="Products correctly assigned (%)");ax.legend()
def matched(ax):
    for i,k in enumerate(["band","separated"]):
        d=records("sawtooth",k+".json")
        pts=[max(d[s+"_p"],d[s+"_q"])/2**1024 for s in ("left","right")]
        ax.plot(pts,[i,i],color=BLUE);ax.scatter(pts,[i,i],color=[TEAL,RUST],s=55)
    ax.axvline(15/16,color="#4a4a4a",ls="--",label="Fourth-bit boundary")
    ax.set(yticks=[0,1],yticklabels=["Narrow band","Separated"],xlabel="Larger prime divided by 2¹⁰²⁴",ylim=(-.4,1.4));ax.legend()
def prefixes(ax):
    vals=[("68-bit either",1757,1227,120000),("2,048-bit either",1737,1178,116223),("2,048-bit named",895,902,116223)]
    for i,(label,a,b,n) in enumerate(vals):
        ax.plot([100*a/n,100*b/n],[i,i],color="#a4b9bf");ax.scatter([100*b/n,100*a/n],[i,i],c=[RUST,TEAL],s=50)
    ax.set(yticks=range(3),yticklabels=[r[0] for r in vals],xlabel="Exact-prefix success (%)")
    ax.plot([],[],"o",color=TEAL,label="Magnitude (either) or network (named)");ax.plot([],[],"o",color=RUST,label="Random (either) or head (named)");ax.legend(fontsize=8,loc="lower right")
def density(ax):
    for s,c in [(2.1,TEAL),(2.6,BLUE),(3.3,RUST)]:
        u=np.linspace(math.sqrt(s),2,180);ax.plot(u,1/(u*math.log(2/math.sqrt(s))),label=f"s = {s:g}",color=c)
    ax.set(xlabel="Normalized larger factor u",ylabel="Conditional density");ax.legend()
def bins(ax):
    s=2.65;u=np.linspace(np.sqrt(s),2,500);ax.plot(u,s/u,color=TEAL)
    ax.axvspan(1.72,1.75,alpha=.23,color=RUST,label="A larger-factor interval");ax.axhspan(1.50,1.54,alpha=.24,color=BLUE,label="A smaller-factor interval")
    ax.set(xlabel="Larger factor u",ylabel="Smaller factor s/u");ax.legend()
def tetra(ax):
    pts=np.array([[0,0,0],[1,0,0],[0,1,0],[1,1,1]])
    for a,b in combinations(pts,2):ax.plot(*np.stack([a,b]).T,color=TEAL)
    ax.scatter(*pts.T,color=RUST,s=45);ax.set(xlabel="x",ylabel="y",zlabel="xy",xticks=[0,1],yticks=[0,1],zticks=[0,1])
def addresses(ax):
    arr=np.fromfunction(lambda j,i:i+5*j,(5,5),dtype=int);ax.imshow(arr,cmap="Blues",origin="lower")
    for j,i in product(range(5),repeat=2):ax.text(i,j,str(arr[j,i]),ha="center",va="center",color="white" if arr[j,i]>14 else "black")
    ax.set(xlabel="Row selector i",ylabel="Column selector j")
def agreement(ax):
    im=ax.imshow([[(i^j).bit_count() for i in range(8)] for j in range(8)],cmap="YlGnBu",origin="lower")
    ax.set(xlabel="Selector x (binary value)",ylabel="Selector y (binary value)");ax.figure.colorbar(im,ax=ax,label="Exposing functional h")
def half(ax):
    for i,(q,p) in enumerate([(3,5),(7,11),(13,19),(23,29)]):
        n=q*p;js=[j/n for j in range((n+1)//2) if math.comb(n,j)%n];ax.scatter(js,[i]*len(js),s=15,color=TEAL)
    ax.set(yticks=range(4),yticklabels=["15","77","247","667"],xlabel="Scaled index j/N",ylabel="Product N",xlim=(-.01,.51))
def masks(ax):
    d=records("pascal","census.csv")
    for lab,c in zip(sorted({r['mask'] for r in d}),[TEAL,RUST,BLUE,"#60537d","#686868","#789273"]):
        x=[r for r in d if r["mask"]==lab and r["factor_bits"]=="9" and r["count_bits"]=="4"]
        if x:ax.plot([int(r["erased"]) for r in x],[100*int(r["top1_correct"])/int(r["products"]) for r in x],".-",color=c,label=lab)
    ax.set(xlabel="Number of erased product bits",ylabel="Best one-guess accuracy (%)");ax.legend(fontsize=8)
def covers(ax):
    for x,y in product(range(2),repeat=2):
        a=x;b=x+y;ax.scatter(a+(0.025 if y else -.025),b,s=90,c=RUST if (a,b)==(1,1) else TEAL)
        ax.annotate(f"({x},{y})",(a,b),xytext=(7,2),textcoords="offset points")
    ax.set(xlabel="First coverage count",ylabel="Second coverage count",xticks=[0,1],yticks=[0,1,2],xlim=(-.15,1.3),ylim=(-.25,2.25))
def blind_cohorts(ax):
    rows=records("sawtooth","blind-cohorts.csv")
    categories=[
        ("Independent, 10–112 bits", [r for r in rows if int(r["product_bits"])<2048]),
        ("Designed, 2,048 bits", [r for r in rows if r["generation"]!="independent"]),
        ("Independent, 2,048 bits", [r for r in rows if r["generation"]=="independent" and int(r["product_bits"])==2048]),
    ]
    for y,(label,cohort) in enumerate(categories):
        hits=sum(int(r["recovered"]) for r in cohort)
        pct=100*hits/len(cohort)
        ax.hlines(y,0,100,color="#dce4e4",lw=2)
        ax.scatter(pct,y,color=TEAL if hits else RUST,s=55,zorder=3)
        ax.annotate(f"{hits}/{len(cohort)}",(pct,y),xytext=(-8 if hits else 8,6),
                    textcoords="offset points",ha="right" if hits else "left")
    ax.set(yticks=range(3),yticklabels=[label for label,_ in categories],
           xlabel="Products recovered within the recorded search budgets (%)",
           xlim=(-4,104),ylim=(-.35,2.55))
def carry_tent(ax):
    t=np.arange(32);d=(t+1)%32;ax.plot(t,2*np.minimum(d,32-d)/32,"o-",ms=3,color=TEAL)
    ax.set(xlabel="Public exponent sum T modulo 32",ylabel="Probability of highest-bit agreement",ylim=(-.04,1.04))
if __name__=="__main__":
    for slug,name,f,three in [("sawtooth","blind-cohorts",blind_cohorts,False),("sawtooth","rows",products,False),("sawtooth","row-decay",row_decay,False),("sawtooth","matched-pairs",matched,False),("prefix-baselines","paired-rates",prefixes,False),("prefix-baselines","conditional-density",density,False),("prefix-baselines","compatible-bins",bins,False),("main/product-hulls","correlation-tetrahedron",tetra,True),("main/product-hulls","address-grid",addresses,False),("main/product-hulls","agreement-face",agreement,False),("pascal","half-row",half,False),("pascal","mask-census",masks,False),("missing-digits","cover-fibers",covers,False),("carries","highest-bit",carry_tent,False)]:
        axes(slug,name,f,three)
