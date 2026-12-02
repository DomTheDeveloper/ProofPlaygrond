"""Render measured scientific figures and LaTeX tables from saved results."""
from pathlib import Path
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE=Path(__file__).resolve().parent
factorial=json.loads((HERE/"batch_benchmark.json").read_text())
geometric=json.loads((HERE/"geometric_benchmark.json").read_text())
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"axes.titlesize":12,
                     "axes.labelsize":10,"legend.fontsize":9,"axes.spines.top":False,
                     "axes.spines.right":False,"savefig.facecolor":"white"})

def plot(data, xkey, series, title, xlabel, filename, xlog=False):
    fig,ax=plt.subplots(figsize=(7.2,3.9),layout="constrained")
    colors=["#0f766e","#c76b1b","#4663a9","#777777"]
    for (key,label),color in zip(series,colors):
        ax.plot([row[xkey] for row in data],[row["median_ms"][key] for row in data],
                marker="o",markersize=4.5,linewidth=1.8,color=color,label=label)
    if xlog:ax.set_xscale("log",base=2)
    ax.set_xticks([row[xkey] for row in data],[str(row[xkey]) for row in data])
    ax.set_yscale("log")
    ax.set_xlabel(xlabel)
    ax.set_ylabel("Median time (milliseconds; log scale)")
    ax.set_title(title,loc="left",fontweight="bold",pad=12)
    ax.grid(axis="y",which="major",color="#d9dfe7",linewidth=.6)
    ax.legend(frameon=False,loc="upper left")
    for suffix in ("pdf","png"):
        fig.savefig(HERE/f"{filename}.{suffix}",dpi=180)
    plt.close(fig)

plot(factorial["cohorts"],"bits",[("batch_factorial","Polynomial factorial batch"),
     ("stream_factorial","Streamed factorial"),("rational_blocks","Rational blocks"),
     ("trial_division","Trial division")],"Complete calls on synthetic semiprimes",
     "Input bit length","factorial_benchmark_plot")
plot(geometric["cohorts"],"degree",[("geometric_convolution","One convolution"),
     ("generic_tree","Generic remainder tree"),("horner","Horner at each point")],
     "Polynomial evaluation over a 40-bit modulus","Polynomial degree = number of points",
     "geometric_benchmark_plot",True)

lines=[r"\begin{center}",r"\begin{tabular}{rrrrr}",r"\toprule",
       r"Bits & Batch & Streaming & Rational & Trial\\",r"\midrule"]
for row in factorial["cohorts"]:
    values=[row["median_ms"][key] for key in ("batch_factorial","stream_factorial","rational_blocks","trial_division")]
    lines.append(str(row["bits"])+" & "+" & ".join(f"{x:.6f}" for x in values)+r"\\")
lines.extend([r"\bottomrule",r"\end{tabular}",r"\end{center}"])
(HERE/"factorial_table.tex").write_text("\n".join(lines)+"\n")
lines=[r"\begin{center}",r"\begin{tabular}{rrrrr}",r"\toprule",
       r"Degree/points & Convolution & Tree & Horner & Horner/conv.\\",r"\midrule"]
for row in geometric["cohorts"]:
    values=[row["median_ms"][key] for key in ("geometric_convolution","generic_tree","horner")]
    lines.append(str(row["degree"])+" & "+" & ".join(f"{x:.6f}" for x in values)+f" & {row['control_over_convolution']['horner']:.2f}"+r"\\")
lines.extend([r"\bottomrule",r"\end{tabular}",r"\end{center}"])
(HERE/"geometric_table.tex").write_text("\n".join(lines)+"\n")
print("Created two figures in PDF/PNG and two LaTeX tables from saved measurements.")
