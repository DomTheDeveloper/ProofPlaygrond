"""Render algebraic work-budget envelopes; these are not measured runtimes."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

out = Path(__file__).resolve().parents[2] / "papers" / "sieve-barriers"
out.mkdir(parents=True, exist_ok=True)
x = np.linspace(.08, .29, 1000)
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11})
fig, ax = plt.subplots(figsize=(8.6, 4.4), layout="constrained")
ax.plot(x, np.maximum(x, .5-1.5*x), color="#173f72", lw=2.5,
        label=r"Unchanged budget: $\max(x,\,1/2-3x/2)$")
ax.plot(x, np.maximum(x-1/18, .5-1.5*x), color="#9a3854", lw=2.3,
        label=r"Conditional region saving $N^{-1/18}$")
ax.plot(x, np.maximum(x, .5-2*x), color="#077c71", lw=2.3,
        label=r"Conditional width $N^{1/2}/K^2$")
ax.scatter([.2, 2/9, 1/6], [.2, 1/6, 1/6],
           color=["#173f72", "#9a3854", "#077c71"], s=50, zorder=5)
ax.axhline(1/6, color="#999999", lw=.8, ls=":")
ax.set(xlabel=r"Resolution exponent $x$, where $K=N^x$",
       ylabel="Power of N in the modeled budget", xlim=(.08, .29), ylim=(.14, .39))
ax.spines[["top", "right"]].set_visible(False)
ax.grid(axis="y", alpha=.15)
ax.legend(loc="upper right", frameon=False, fontsize=9)
fig.savefig(out / "budget-envelope.pdf")
fig.savefig(out / "budget-envelope.png", dpi=170)
