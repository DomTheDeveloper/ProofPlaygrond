"""Render saved, bounded experiment data; performs no new counting experiment.

By Dom the Developer. Requires matplotlib. Run from any working directory.
"""

from pathlib import Path
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
record = json.loads((HERE.parent / "experiment" / "diagram-results.json").read_text())
case = next(item for item in record["cases"] if item["N"] == 253)
labels = ["x then y", "y then x", "Interleaved LSB", "Interleaved MSB", "Middle-out", "Outside-in"]
colors = ["#163a5f", "#227c91", "#c57424", "#8f5ab3", "#b74153", "#5a8060"]
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "pdf.fonttype": 42})
fig, (ax, bar) = plt.subplots(1, 2, figsize=(10.4, 4.4), gridspec_kw={"width_ratios": [1.75, 1]})

for i, (entry, label, color) in enumerate(zip(case["orders"], labels, colors)):
    widths = entry["layer_widths"]
    assert sum(widths) == entry["reachable_layer_states"]
    ax.plot(range(len(widths)), widths, label=label, color=color,
            linewidth=2.2 if i < 2 else 1.45, linestyle="-" if i < 2 else "--",
            marker="o" if i < 2 else None, markersize=3)
ax.axvline(8, color="#9da5ad", linewidth=1, linestyle=":", zorder=0)
ax.annotate("Blocked cut: 19 states", xy=(8, 19), xytext=(5.6, 54),
            fontsize=9, arrowprops={"arrowstyle": "->", "color": "#4c5661"}, color="#253545")
ax.set(xlabel="Input bits read", ylabel="Distinct states at layer", xlim=(0, 16), ylim=(0, 163))
ax.set_xticks(range(0, 17, 2))
ax.grid(axis="y", color="#dce1e7", linewidth=0.65)
ax.set_axisbelow(True)
ax.legend(loc="upper left", ncols=2, fontsize=8, frameon=False, columnspacing=1.1)

sizes = [entry["reachable_layer_states"] for entry in case["orders"]]
bar.barh(labels, sizes, color=colors, height=0.63)
bar.invert_yaxis()
bar.set(xlabel="Total layer states (including terminals)", xlim=(0, 785))
bar.set_xticks([0, 200, 400, 600])
bar.grid(axis="x", color="#dce1e7", linewidth=0.65)
bar.set_axisbelow(True)
for i, value in enumerate(sizes):
    bar.text(value + 12, i, str(value), va="center", fontsize=10)
for axis in (ax, bar):
    axis.spines[["top", "right"]].set_visible(False)
    axis.spines[["bottom", "left"]].set_color("#aeb8c2")

fig.suptitle("N = 253: exact graph sizes under six bit orders", fontsize=14, weight="bold", y=0.995)
fig.text(0.5, 0.018, "All orders count 220 solutions. Each is compiled from 65,536 padded truth positions.",
         ha="center", fontsize=9, color="#465462")
fig.tight_layout(rect=(0, 0.075, 1, 0.95), w_pad=2.4)
metadata = {"Creator": "Dom the Developer", "Title": "Exact binary collision graphs at N=253"}
fig.savefig(HERE / "layer-widths-253.pdf", bbox_inches="tight", metadata=metadata)
fig.savefig(HERE / "layer-widths-253.png", dpi=180, bbox_inches="tight", metadata={"Author": "Dom the Developer"})
print(json.dumps({"N": 253, "orders": labels, "total_states": sizes, "truth_positions": case["full_truth_assignments"]}))
