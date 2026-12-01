"""Reproduce the measured batch figure and TeX tables from committed JSON."""
from pathlib import Path
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def main():
    rsa = Path(__file__).resolve().parents[2]
    data = rsa / 'artifacts/hh-batch'
    output = rsa / 'papers/sieve-barriers'
    filtering = json.loads((data / 'filter-verification.json').read_text())
    collision = json.loads((data / 'collision-verification.json').read_text())
    mask = json.loads((data / 'mask-verification.json').read_text())
    independent = json.loads((data / 'guard-verification.json').read_text())
    cohort = next(c for c in filtering['cohorts'] if c['name'] == 'complete_generic_classes')
    raw, aligned = (cohort['methods'][s] for s in ('raw', 'aligned'))
    rows = [raw, aligned]
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.spines.top':False,
                         'axes.spines.right':False,'pdf.fonttype':42})
    fig, axes = plt.subplots(1, 2, figsize=(8.5, 3.5), constrained_layout=True)
    bottom = [0, 0]
    for field, label, color in [('T_setup','Setup','#8394a4'),
                                ('T_online','Shared scan','#173f72'),
                                ('T_verify','Exact recovery','#a54d6c')]:
        values = [r['cost'][field]['seconds'] for r in rows]
        axes[0].bar(['Raw groups','Aligned groups'], values, bottom=bottom, color=color,
                    width=.55, label=label)
        bottom = [x+y for x,y in zip(bottom,values)]
    axes[0].set(ylabel='Seconds',title='120 rows; allocation tracing enabled')
    axes[0].legend(fontsize=8,frameon=False)
    axes[0].grid(axis='y',alpha=.18);axes[0].set_axisbelow(True)
    bench = collision['guard_benchmarks']
    axes[1].loglog([x['H'] for x in bench],[x['blocked_seconds'] for x in bench],
                   'o-',label='Blocked guard',color='#173f72',linewidth=1.8)
    axes[1].loglog([x['H'] for x in bench],[x['linear_seconds'] for x in bench],
                   's-',label='Linear product',color='#008a80',linewidth=1.8)
    axes[1].set(xlabel='Guard bound H',ylabel='Seconds',title='Exact guard product; tracing disabled')
    axes[1].legend(fontsize=8,frameon=False);axes[1].grid(alpha=.18)
    fig.savefig(output/'batch-comparison.pdf')
    fig.savefig(output/'batch-comparison.png',dpi=180)
    plt.close(fig)

    lines = [r'\section{Batch verification and measured costs}',
             r'All runs used one Python 3.12.14 process on Linux with the exposed Intel Xeon Platinum 8573C CPU. These are finite correctness checks and one-pass measurements. The predicate cohort timings enable Python allocation tracing; the guard timings disable tracing and measure memory in separate calls. The two timing protocols are not directly comparable.',
             r'\subsection{Exact mask and arithmetic checks}',
             r'The independent mask verifier checks the moment identities, affine template maps, incidence correlations, and stationary-row realization without using factors to construct the rows. The optimized polynomial routines are checked against independent dense multiplication, monic long division, formal-series recurrence and Horner evaluation over 18 moduli, including composite rings and zero divisors.',
             r'\begin{center}\small\begin{tabular}{lr}\toprule Check & Count\\\midrule']
    counts = [('Raw mask identities',mask['counts']['raw_masks']),
              ('Affine-template identities',mask['counts']['affine_template_checks']),
              ('Centered incidence correlations',mask['counts']['centered_pair_correlations']),
              ('Stationary realizations',mask['counts']['realized_stationary_rows']),
              ('Independent polynomial products',collision['checks']['polynomials']['multiplications']),
              ('Independent monic remainders',collision['checks']['polynomials']['monic_remainders']),
              ('Independent series inverses',collision['checks']['polynomials']['series_inverses']),
              ('Horner evaluation points',collision['checks']['polynomials']['evaluated_points']),
              ('Optimized guard product/status cases',collision['checks']['guards']['cases']),
              ('Candidate-index enumeration cases',collision['checks']['accepted_indices']['cases']),
              ('Independent block-product guard cases',independent['cases'])]
    lines += [f'{label} & {value:,}\\\\' for label,value in counts]
    lines += [r'\bottomrule\end{tabular}\end{center}',
              'All assertions passed. The mask suite took %.3f seconds; the independent guard suite took %.3f seconds. The latter used no retained index and reported a process peak RSS of %s KiB. The complete JSON records identify the remaining suite timings, finite input ranges and memory scopes.' % (mask['elapsed_seconds'],independent['elapsed_seconds'],f"{independent['cost_record']['S_peak']['process_peak_RSS_KiB']:,}"),
              r'\subsection{The complete 120-signature cohort}',
              r'For $N=47897$, $m=7$, $\sigma=1$ and $L=15$, the public CRT construction creates all $15\varphi(15)=120$ raw signatures. Its coefficients use only $N$ and the declared modular parameters. The window is $0\le i<7680$; known factors are used separately to check witness retention. Translation leaves $\varphi(15)=8$ centered classes.',
              r'\begin{center}\small\begin{tabular}{lrr}\toprule Quantity & Raw & Aligned\\\midrule']
    for key,label in [('groups','Groups'),('union_scan_positions','Positions scanned'),
                      ('predicate_checks','Local predicate checks'),
                      ('shared_group_candidates','Shared candidate entries'),
                      ('row_candidate_incidences','Expanded recovery incidences')]:
        lines.append(f"{label} & {raw['statistics'][key]:,} & {aligned['statistics'][key]:,}\\\\")
    for key,label in [('T_setup','Setup (seconds)'),('T_online','Scan (seconds)'),('T_verify','Recovery (seconds)')]:
        lines.append(f"{label} & {raw['cost'][key]['seconds']:.6f} & {aligned['cost'][key]['seconds']:.6f}\\\\")
    lines += [r'\bottomrule\end{tabular}\end{center}']
    query_ratio=raw['cost']['T_online']['seconds']/aligned['cost']['T_online']['seconds']
    total_ratio=sum(raw['cost'][key]['seconds'] for key in ('T_setup','T_online','T_verify'))/sum(aligned['cost'][key]['seconds'] for key in ('T_setup','T_online','T_verify'))
    lines += [f'The shared scan was {query_ratio:.2f} times faster in this controlled run. Including setup and every exact recovery attempt, the ratio was {total_ratio:.2f}. All 120 true row witnesses survived, with 127 proper-split hits because additional valid orientations also occurred. The expanded incidence count did not change.',
              r'\textbf{Comparison with the HH baseline.} This timing compares two finite predicate scanners. The unfiltered HH collision routine already shares a baby list. For this complete centered family, the full-period formula gives $J\varphi(15)/4=2J$ baby entries, before shifted-window boundaries. Thus the 120-to-8 grouping improvement does not establish a gain over the original HH collision budget.',
              r'Traced peaks were 18,298,672 bytes for raw grouping and 9,911,368 for alignment. They include the retained independent oracle and earlier report metadata, and exclude native/interpreter process memory. They are not isolated engine memory measurements. The shared $(3,5)$ square flags occupy eight payload bytes; build time was %.9f seconds, amortized over three distinct input products as %.9f seconds each. Repeated rows are not counted as distinct inputs.' % (filtering['shared_index']['build_seconds'],filtering['shared_index']['build_seconds_per_distinct_input']),
              r'Other cohorts include equal masks, degenerate stationary rows, and a 648-bit known-witness control. The equal-mask and large-integer fixtures use known factors to choose cancelling coefficients or windows. No unknown-RSA discovery performance is claimed.',
              r'\subsection{Blocked order-guard product}',
              r'The benchmark computes the exact product at modulus $N=1000000007$ and $\alpha=5$. Every optimized product equals an independent streaming product; every resulting gcd is one. These are order-certificate computations, not factoring trials.',
              r'\begin{center}\small\begin{tabular}{rrrr}\toprule $H$ & Blocked seconds & Linear seconds & Linear / blocked\\\midrule']
    for entry in bench:
        lines.append(f"{entry['H']:,} & {entry['blocked_seconds']:.6f} & {entry['linear_seconds']:.6f} & {entry['linear_over_blocked_time_ratio']:.3f}\\\\")
    lines += [r'\bottomrule\end{tabular}\end{center}',
              r'The blocked implementation is faster only at the largest size in this final single-pass run. At $H=1048576$, the separate traced-memory calls report 970,418 bytes for the blocked guard and 200 bytes for the streaming product. The faster asymptotic arithmetic construction trades additional workspace for fewer operations; these four timings do not fit or prove an empirical exponent.',
              r'\begin{center}\includegraphics[width=\linewidth]{batch-comparison.pdf}\end{center}',
              r'\textbf{Figure.} Observed wall times in the declared controlled workloads. The left panel uses allocation tracing; the right panel does not. All values come from the accompanying JSON records.',
              r'\subsection{Actual modular collisions and API preservation}',
              r'With $N=100160063$, rows $(a,b,m,\sigma)=(1,2,3,1)$ and $(2,1,3,1)$, primes $5,7$, $\beta=2$, and window $3300\le i<3400$, the implementation constructs one centered batch with 33 baby entries and two giants. The order guard certifies $H=127$. A degree-two giant polynomial yields a proper gcd and recovers $10007\cdot10009$. The measured call took 0.001022090 seconds without tracing; a separate memory call peaked at 26,590 bytes.',
              r'The single-row $N=47897$ fixture also reaches the polynomial-gcd branch, using eight babies, one giant and $H=29$; it recovers $211\cdot227$ in 0.000369277 seconds. These examples establish actual collision execution rather than merely testing candidate masks. Their rows and windows are supplied finite fixtures.',
              r'Fourteen edge fixtures cover true and spurious whole-modulus matches, guard factors, low-order witnesses, nonunit bases, negative windows, signed weights, degenerate masks, square inputs, prime inputs and empty windows. Candidate enumeration is independently checked on 600 signed or disjoint interval cases. A large-CRT case selects the raw plan instead of an aligned order span above $10^{10}$. The shared predicate engine separately scans 27 positions across three distant intervals rather than filling its more-than-$7\cdot10^{10}$-position envelope.',
              r'Eight default atlas outputs match the synchronized main-branch baseline exactly. The earlier single-row output agrees after excluding its runtime-dependent Python object-size measurement; the factor data and other fields agree. The new filter and collision requests serialize as JSON and include the six-part ledger. These comparisons are recorded in \code{integration.json}.']
    (output/'batch-measurements.tex').write_text('\n\n'.join(lines)+'\n')


if __name__ == '__main__':
    main()
