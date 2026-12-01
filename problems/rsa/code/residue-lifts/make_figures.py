#!/usr/bin/env python3
"""Generate vector figures and measured-result LaTeX for The Residue Engine."""
from pathlib import Path
import json
import math
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from compressed import odd_count, odd_prime_power_cylinders, two_count

ROOT=Path(__file__).resolve().parents[4]
PAPER=ROOT/"problems/rsa/papers/residue-lifts"
DATA=ROOT/"problems/rsa/artifacts/residue-lifts"
FIG=PAPER/"figures"
FIG.mkdir(parents=True,exist_ok=True)
NAVY="#142C42"; TEAL="#008C95"; GOLD="#D18C35"; MUTED="#657580"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,
                     "axes.spines.top":False,"axes.spines.right":False,
                     "axes.edgecolor":"#A6B5BE","axes.labelcolor":NAVY,
                     "text.color":NAVY,"xtick.color":MUTED,"ytick.color":MUTED,
                     "savefig.bbox":"tight","pdf.fonttype":42})

# Exact residue locations; these are data, not a decorative random texture.
fig,ax=plt.subplots(figsize=(9,3.65),facecolor=NAVY)
ax.set_facecolor(NAVY)
for e in range(1,8):
    m=3**e
    rows=odd_prime_power_cylinders(1,3,e)
    residues=sorted(s for r,d in rows for s in range(r,m,d))
    ax.scatter(np.array(residues)/m,np.full(len(residues),8-e),s=11 if e<5 else 5,
               c=GOLD if e%2==0 else "#54D0C9",marker="|",linewidths=1.4)
    ax.text(-.055,8-e,f"$3^{e}$",color="white",ha="right",va="center",fontsize=11)
    ax.text(1.035,8-e,f"{len(residues):,} residues / {len(rows)} classes",
            color="#C7E2E4",va="center",fontsize=9)
ax.set_xlim(-.075,1.39);ax.set_ylim(.35,7.7);ax.axis("off")
ax.text(-.055,7.7,"EXACT LOCAL SUMS",color="#54D0C9",fontsize=9,weight="bold")
ax.text(-.055,.05,"N = 1 modulo each power of 3  •  locations scaled to one period",
        color="#C7E2E4",fontsize=9)
fig.savefig(FIG/"cover.pdf",facecolor=NAVY);plt.close(fig)

fig,axes=plt.subplots(1,2,figsize=(9,3.3))
es=np.arange(1,17)
for p,n,label,color,style in [(3,1,"3: residue",TEAL,"-"),(3,2,"3: nonresidue",TEAL,"--"),
                             (5,1,"5: residue",GOLD,"-"),(5,2,"5: nonresidue",GOLD,"--")]:
    axes[0].plot(es,[odd_count(n,p,int(e))/p**int(e) for e in es],style,
                 color=color,lw=2,label=label)
for n,label,color in [(1,"N = 1 mod 8",TEAL),(3,"N = 3 or 7 mod 8",NAVY),(5,"N = 5 mod 8",GOLD)]:
    axes[1].plot(es,[two_count(n,int(e))/2**int(e) for e in es],lw=2,color=color,label=label)
for ax,title in zip(axes,["Odd prime powers","Powers of two"]):
    ax.set_title(title,loc="left",weight="bold",fontsize=11)
    ax.set_xlabel("Exponent E");ax.set_ylabel("Allowed fraction of one period")
    ax.set_xticks([1,4,8,12,16]);ax.grid(axis="y",alpha=.15)
    ax.legend(frameon=False,fontsize=8)
fig.tight_layout();fig.savefig(FIG/"densities.pdf");plt.close(fig)

data=json.loads((DATA/"candidate_benchmark.json").read_text())
labels={"prime":"Prime base\n6,285 survivors","powers":"Prime powers\n1,686 survivors",
        "wider_prime":"Wider prime base\n818 survivors"}
methods=[("scalar","Scalar",MUTED),("segmented","Segmented",GOLD),("split_crt","Split CRT",TEAL)]
fig,ax=plt.subplots(figsize=(9,3.9))
for j,(key,name,color) in enumerate(methods):
    xs=[]
    for base in labels:
        row=next(r for r in data["summaries"] if r["base"]==base and r["bits"]==2048
                 and r["width"]==1048576 and r["method"]==key)
        xs.append(1000*row["median_T_online_seconds"])
    yy=np.arange(3)+(.24*(j-1))
    ax.barh(yy,xs,height=.21,color=color,label=name)
    for x,y in zip(xs,yy):ax.text(x*1.12,y,f"{x:.3f}",va="center",fontsize=8)
ax.set_xscale("log");ax.set_xlim(.25,700);ax.invert_yaxis()
ax.set_yticks(range(3),list(labels.values()));ax.set_xlabel("Complete ordered extraction, milliseconds (log scale)")
ax.grid(axis="x",alpha=.12);ax.legend(frameon=False,ncol=3,loc="lower right")
ax.set_title("Same 2048-bit kernel input • 1,048,576 integer positions • three-round medians",
             loc="left",fontsize=10,pad=14)
fig.tight_layout();fig.savefig(FIG/"reporting.pdf");plt.close(fig)

fig,ax=plt.subplots(figsize=(8.8,3.1))
r=np.linspace(1.001,2,600);t=1/r
ax.plot(r,r/(r-1),color=NAVY,lw=2,label=r"sum $p+q$")
ax.plot(r,np.sqrt(3+t*t)/(3-t*t),color=TEAL,lw=2,label=r"$\sqrt{3p^2+q^2}$")
ax.plot(r,np.sqrt(1-t*t)/(1+t*t),color=GOLD,lw=2,label=r"$\sqrt{p^2-q^2}$")
ax.set_yscale("log");ax.set_ylim(.02,1200);ax.set_xlabel("Factor ratio p/q")
ax.set_ylabel("Inverse sensitivity dp/d(measurement)")
ax.grid(axis="y",alpha=.15);ax.legend(frameon=False)
fig.tight_layout();fig.savefig(FIG/"conditioning.pdf");plt.close(fig)

tables=[]
tables.append(r"\begin{tabular}{@{}lrrrr@{}}\toprule Base & Survivors & Scalar ms & Segment ms & CRT ms\\\midrule")
for base,name in [("prime","Prime"),("powers","Powers"),("wider_prime","Wider prime")]:
    rows=[next(r for r in data["summaries"] if r["base"]==base and r["bits"]==2048
               and r["width"]==1048576 and r["method"]==key) for key,_,_ in methods]
    tables.append(f"{name} & {rows[0]['candidates']:,} & "+" & ".join(f"{r['median_T_online_seconds']*1000:.3f}" for r in rows)+r"\\")
tables.append(r"\bottomrule\end{tabular}")
(PAPER/"reporting-table.tex").write_text("\n".join(tables)+"\n")

bench=json.loads((DATA/"compressed_benchmark.json").read_text())
tables=[r"\begin{tabular}{@{}llrrrr@{}}\toprule Target & Odd powers & Classes & Period bits & Count ms & Select ms\\\midrule"]
for r in bench["records"]:
    if r["profile"] not in ("3^16","3^1024","mixed"):continue
    powers=r"$3^{16}5^87^4$" if r["profile"]=="mixed" else "$"+r["profile"].replace("^16","^{16}").replace("^1024","^{1024}")+"$"
    tables.append(f"{r['target']} & {powers} & {r['cylinders']:,} & {r['effective_period_bits']:,} & {r['median_ns']['T_online_count_ns']/1e6:.3f} & {r['median_ns']['T_online_select_ns']/1e6:.3f}"+r"\\")
tables.append(r"\bottomrule\end{tabular}")
(PAPER/"compressed-table.tex").write_text("\n".join(tables)+"\n")
print("Wrote four vector figures and two tables from canonical records.")
