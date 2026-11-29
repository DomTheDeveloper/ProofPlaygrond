"""Reconstruct the rising-row diagram and the all-height wedge from integer products."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

from tooth_events import crossings, row_primes

OUT = Path(__file__).resolve().parents[2] / "artifacts" / "tooth-midpoint"
DARK = "#182528"
TEAL = "#157069"
GREY = "#576061"


def row_plot():
    primes = row_primes(10)
    fig, axes = plt.subplots(1, 2, figsize=(12.2, 5.2), constrained_layout=True)
    rows = []
    for r, prime in enumerate(primes[1:], 1):
        cols = primes[:r]
        indices = [r*(r-1)//2 + j+1 for j in range(r)]
        heights = [prime*q for q in cols]
        rows.append((indices, heights))
        axes[0].plot(indices, heights, ".-", color=DARK, ms=5, lw=1.3)
        axes[1].plot(heights, indices, ".-", color=DARK, ms=5, lw=1.3)
    for col in range(9):
        ys = [values[col] for indices, values in rows if len(values)>col]
        xs = [indices[col] for indices, values in rows if len(values)>col]
        color = plt.get_cmap("tab10")(col)
        axes[0].plot(xs, ys, lw=1.1, alpha=.72, zorder=0, color=color)
        axes[1].plot(ys, xs, lw=1.1, alpha=.72, zorder=0, color=color)
    axes[0].axhline(187, color=GREY, ls="--", lw=1)
    axes[1].axvline(187, color=GREY, ls="--", lw=1)
    for h in crossings(primes, 187):
        i = float(h.index)
        color = "white" if h.left else TEAL
        axes[0].scatter(i, 187, s=61, facecolor=color, edgecolor=DARK, linewidth=1.3, zorder=4)
        axes[1].scatter(187, i, s=61, facecolor=color, edgecolor=DARK, linewidth=1.3, zorder=4)
        label = f"i = {i:.1f}" if h.left else "i = 20  (11 × 17)"
        axes[1].annotate(label, (187, i), xytext=(8,-10 if h.left else -15),
                         textcoords="offset points", fontsize=8, color=DARK)
    axes[0].set(title="Rising prime-product rows", xlabel="Pair index i", ylabel="Product N")
    axes[1].set(title="The same rows at N = 187", xlabel="Product N", ylabel="Pair index i")
    for ax in axes:
        ax.grid(alpha=.17)
        ax.spines[["top","right"]].set_visible(False)
    handles = [Line2D([], [], marker="o", linestyle="", markeredgecolor=DARK,
                      markerfacecolor=f, label=l) for f,l in
               [(TEAL, "Exact prime-product vertex"), ("white", "Interior crossing")]]
    axes[0].legend(handles=handles, loc="upper left", fontsize=8, frameon=False)
    fig.savefig(OUT / "tooth-slice-187.png", dpi=160)
    plt.close(fig)


def wedge_plot():
    a, b = 7, 11
    x = list(range(b+1, 50))
    primes = [v for v in row_primes(20) if b<v<=x[-1]]
    fig, ax = plt.subplots(figsize=(7.6,4.4), constrained_layout=True)
    ax.fill_between(x, [a*t for t in x], [b*t for t in x], color="#cbe5dd",
                    label="Open interval  7P < N < 11P")
    for q, color in ((a,GREY), (b,TEAL)):
        ax.plot(x,[q*t for t in x], color=color, lw=1.2, label=f"N = {q}P")
        ax.scatter(primes,[q*t for t in primes], color=DARK, s=18, zorder=3)
    ax.axhline(187, color=GREY, linestyle="--", lw=1)
    for prime in primes:
        if a*prime < 187 < b*prime:
            ax.scatter(prime,187,s=60,facecolor="white",edgecolor=DARK,zorder=4)
    ax.scatter(17,187,s=62,color=TEAL,edgecolor=DARK,zorder=5)
    ax.annotate("17 × 11", (17,187),xytext=(-3,24),textcoords="offset points",fontsize=9)
    ax.annotate("N = 187",(47,187),xytext=(0,-16),textcoords="offset points",ha="right",fontsize=9)
    ax.set(xlabel="Row prime P (boundaries shown continuously)",ylabel="Product height N",
           title="The erasure region between consecutive columns 7 and 11")
    ax.spines[["top","right"]].set_visible(False)
    ax.legend(loc="upper left",frameon=False,fontsize=9)
    fig.savefig(OUT / "erasure-wedge.png", dpi=160)
    plt.close(fig)


if __name__ == "__main__":
    row_plot()
    wedge_plot()
