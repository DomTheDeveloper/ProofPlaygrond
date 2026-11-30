"""Plot the derived exponents and the verified quartic for N=41449."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

OUT=Path(__file__).parent
ink="#1c3145"
teal="#087f75"
amber="#ad590b"


def main():
    example=json.loads((OUT/"disconnected_example.json").read_text())
    n=example["N"]
    mp.mp.dps=55
    s=mp.j*mp.sqrt(3)
    omega=(s-1)/2
    coefficients=[u+v*omega for u,v in reversed(example["q"])]
    def relative_size(b):
        alpha=(mp.sqrt(4*n-3*b*b)-s*b)/2
        return float(abs(mp.polyval(coefficients,alpha))/mp.power(n,mp.mpf(example["m"])/2))
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"text.color":ink,
                         "axes.labelcolor":ink,"xtick.color":ink,"ytick.color":ink,
                         "axes.spines.top":False,"axes.spines.right":False,
                         "axes.edgecolor":"#85939c","pdf.fonttype":42})
    fig,axes=plt.subplots(1,2,figsize=(8.2,3.1),layout="constrained")
    ax=axes[0]
    m=np.arange(1,13)
    beta=m/(4*m+2)
    ax.axhline(.25,color="#74818b",lw=1,ls="--")
    ax.plot(m,.5-beta,"o-",lw=1.7,ms=3,color=teal,label="Whole search")
    ax.plot(m,beta,"o-",lw=1.7,ms=3,color=amber,label="One block")
    ax.set(xlabel="Multiplicity  m",ylabel="Exponent of N",xticks=[1,2,3,4,6,8,10,12])
    ax.set_yticks([1/6,1/5,1/4,3/10,1/3],["1/6","1/5","1/4","3/10","1/3"])
    ax.set_title("How degree changes the search",loc="left",fontsize=11,weight="bold")
    ax.grid(axis="y",color="#e6ebed",linewidth=.6)
    ax.legend(loc="lower right",frameon=False,fontsize=8)
    ax=axes[1]
    bs=np.arange(39,88)
    vals=np.array([relative_size(int(b)) for b in bs])
    covered={b for lo,hi in example["ranges"] for b in range(lo,hi+1)}
    exact=np.array([int(b) in covered for b in bs])
    for lo,hi in example["ranges"]:
        ax.axvspan(lo-.45,hi+.45,color="#e2f2ed",zorder=0)
    ax.axhline(1,color=ink,lw=1,ls="--")
    ax.plot(bs,vals,color="#a7b3ba",lw=.85,zorder=1)
    ax.scatter(bs[exact],vals[exact],s=9,color=teal,zorder=2)
    ax.scatter(bs[~exact],vals[~exact],s=10,color=amber,zorder=2)
    ax.annotate("75 fails",xy=(75,relative_size(75)),xytext=(70,1.51),
                arrowprops={"arrowstyle":"-","lw":.8,"color":ink},fontsize=8)
    ax.set(xlim=(39,87),ylim=(0,1.8),xlabel="Integer coordinate  b",
           ylabel=r"$|Q(\alpha)|/N$",xticks=[40,50,60,70,75,80,85],yticks=[0,.5,1,1.5])
    ax.set_title("One quartic, two empty intervals",loc="left",fontsize=11,weight="bold")
    fig.savefig(OUT/"exponents-and-arcs.pdf",bbox_inches="tight")
    fig.savefig(OUT/"exponents-and-arcs.svg",bbox_inches="tight")


if __name__=="__main__":
    main()
