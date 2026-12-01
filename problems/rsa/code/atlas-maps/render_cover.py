"""Reproduce HH-cover publication figures and tables from committed JSON.

The left figure is a finite candidate-count comparison. The right figure
plots a proved lower bound for a specified complete explicit representation;
it is not a fitted runtime exponent or a general factoring lower bound.
"""
from pathlib import Path
import json

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def main():
    rsa = Path(__file__).resolve().parents[2]
    data = rsa / 'artifacts/hh-cover'
    output = rsa / 'papers/sieve-barriers'
    report = json.loads((data / 'solver-verification.json').read_text())
    coverage = json.loads((data / 'coverage-verification.json').read_text())
    actual = json.loads((data / 'actual-row-verification.json').read_text())
    partition = json.loads((data / 'partition-verification.json').read_text())
    review = json.loads((data / 'solver-review.json').read_text())
    by_case = {}
    for measurement in report['measurements']:
        by_case.setdefault(measurement['case'], {})[measurement['configuration']] = measurement
    semiprimes = [by_case[name] for name in
                  ('example_47897', 'example_100160063', 'unequal_32_bit',
                   'balanced_40_bit', 'balanced_48_bit')]
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9,
                         'axes.spines.top': False, 'axes.spines.right': False,
                         'pdf.fonttype': 42})
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.65), constrained_layout=True)
    bits = [c['full_shared']['N_bits'] for c in semiprimes]
    common = [c['full_shared']['result']['parameters']['J_common_window'] for c in semiprimes]
    narrowed = [c['narrow_shared']['result']['collision']['metrics']['baby_entries'] for c in semiprimes]
    axes[0].semilogy(bits, common, 'o-', color='#173f72', label='Common window', linewidth=1.8)
    axes[0].semilogy(bits, narrowed, 's-', color='#a54d6c', label='Narrowed shared union', linewidth=1.8)
    axes[0].set(xlabel='Input length (bits)', ylabel='Explicit baby entries',
                title='Measured counts: five synthetic semiprimes', xticks=bits)
    axes[0].grid(alpha=.18)
    axes[0].legend(frameon=False, fontsize=8, loc='upper left')
    kappa = [i / 1500 for i in range(1, 500)]
    row = kappa
    baby = [.5 - 1.5 * x for x in kappa]
    envelope = [max(x, y) for x, y in zip(row, baby)]
    axes[1].plot(kappa, row, '--', color='#8295a7', label='Cell-record exponent')
    axes[1].plot(kappa, baby, ':', color='#a54d6c', label='Forced-axis list exponent', linewidth=1.8)
    axes[1].plot(kappa, envelope, color='#173f72', linewidth=2.3, label='Required maximum')
    axes[1].scatter([1/5, 1/6], [1/5, 1/4], color=['#173f72', '#a54d6c'], s=25, zorder=4)
    axes[1].annotate('minimum 1/5', (1/5, 1/5), xytext=(.225, .075),
                     arrowprops={'arrowstyle': '-', 'color': '#173f72'}, fontsize=8)
    axes[1].annotate('at 1/6: 1/4', (1/6, 1/4), xytext=(.035, .19),
                     arrowprops={'arrowstyle': '-', 'color': '#a54d6c'}, fontsize=8)
    axes[1].set(xlabel=r'Parameter exponent $\kappa$ in $K=N^{\kappa+o(1)}$',
                ylabel='Exponent in N; logarithms suppressed',
                title='Proved complete-representation lower bound',
                xlim=(0, 1/3), ylim=(0, .52),
                xticks=[0, 1/6, 1/5, 1/3], xticklabels=['0', '1/6', '1/5', '1/3'])
    axes[1].legend(frameon=False, fontsize=7.7, loc='upper right')
    axes[1].grid(alpha=.18)
    fig.savefig(output / 'cover-results.pdf')
    fig.savefig(output / 'cover-results.png', dpi=180)
    plt.close(fig)

    lines = [r'\section{Verification of the complete covering search}',
             r'\label{sec:cover-measurements}',
             r'The following records concern the new $N$-only covering component. The solver receives only $N$ and a declared public configuration. Known factors construct synthetic input products and check returned splits, but are never passed to row generation, interval narrowing, planning or collision search. Each timed call includes all component prechecks, flag build, generation, planning, guard, collision and verification. The ordinary atlas profile, its default bounded factoring portfolio, and other optional analyses are outside these component timings.',
             r'\subsection{Independent exact verification}',
             r'\begin{center}\small\begin{tabular}{lr}\toprule Check & Count\\\midrule']
    checks = [('Complete public-input covers', coverage['counts']['complete_covers']),
              ('Pruned public-input covers', coverage['counts']['pruned_covers']),
              ('Reduced-basis certificates', coverage['counts']['lattice_certificates']),
              ('Brute shortest-vector comparisons', coverage['counts']['brute_shortest_vector_checks']),
              ('Eligible integer source cells', coverage['counts']['integer_cell_coverage']),
              ('True weighted factor witnesses', coverage['counts']['factor_witnesses']),
              ('Witnesses with composite cofactor', coverage['counts']['composite_cofactor_witnesses']),
              ('Actual-row structural checks', actual['counts']['rows']),
              ('Signed/nonprimitive axis variants', actual['counts']['nonprimitive_variants']),
              ('Phase-lift comparisons with exhaustive oracle', actual['counts']['phase_optimization_checks']),
              ('Production hierarchy versus all legal cuts', partition['cases']),
              ('Hierarchy baby entries checked by brute force', partition['emitted_babies_checked']),
              ('Integers in the independent solver oracle', review['oracle_cases']),
              ('Independent signed source-window rows', review['source_window_checks']['synthetic_signed_rows'])]
    lines += [f'{name} & {count:,}\\\\' for name, count in checks]
    lines += [r'\bottomrule\end{tabular}\end{center}',
              r'All assertions passed. The independent solver oracle checked every $N=2,\ldots,500$, with fresh-prime shortcuts disabled: 95 prime results and 404 proper splits, with no unresolved or incorrect result. Of the prime results, 93 used complete-cover exhaustion; the other two were $N=2$ and an empty complete cover. Additional signed-window checks compared 5,068 eligible integral values with independently evaluated rational extrema. The primary component suite separately checked 1,200 signed-extremum configurations and 906 integral values.',
              r'Resource caps, identity and zero bases, an empty base list, noncoprime parameters, prime powers and products with more than two factors were checked explicitly. Capped and unsuccessful base searches remained inconclusive. Arithmetic fixtures up to 512 bits validate the covering identities and certificates only; they do not enumerate the enormous corresponding baby windows or demonstrate large-integer factoring.',
              r'\subsection{Complete public-input workloads}',
              r'The timing protocol is one untraced call per input and configuration, on Python 3.12.14, Linux, with the exposed Intel Xeon Platinum 8573C CPU. Seven inputs and four configurations give 28 calls, all with verified outcomes. There is no empirical exponent fit, repeated-trial confidence interval, or claim of practical RSA reach. The main comparison fixes $m=1$ and $m_0=\lceil N^{1/5}\rceil$ and changes only source-window narrowing.',
              r'\begin{center}\small\setlength{\tabcolsep}{4pt}',
              r'\begin{tabular}{rrrrrrr}\toprule $N$ & Bits & Rows & $J$ & Narrow $D$ & Full s & Narrow s\\\midrule']
    for case in by_case.values():
        full, narrow = (case[k] for k in ('full_shared', 'narrow_shared'))
        r = narrow['result']
        lines.append('%d & %d & %s & %s & %s & %.6f & %.6f\\\\' % (
            narrow['N'], narrow['N_bits'], f"{r['coverage']['emitted_row_count']:,}",
            f"{r['parameters']['J_common_window']:,}",
            f"{r['collision']['metrics']['baby_entries']:,}",
            full['result']['seconds']['total'], r['seconds']['total']))
    lines += [r'\bottomrule\end{tabular}\end{center}',
              r'Here $J$ is the common-window capacity, not a claim that every execution materializes all $J$ babies. For $N=101^3=1030301$, the full-window guard returns a factor before list construction. With narrowing, the same input reaches the batch-gcd branch and verifies $101\cdot10201$. The prime control $N=1000000007$ reaches certified complete-cover exhaustion in every configuration.',
              r'For the 48-bit product $175160479300297=11600011\cdot15100027$, narrowing changes the shared baby list from 5,647 to 1,705 entries. Both $m=1$ calls reach the polynomial batch-gcd branch after processing all 7,357 giant rows. These are observed list sizes and wall times on this input, not asymptotic speed claims.',
              r'\begin{center}\includegraphics[width=\linewidth]{cover-results.pdf}\end{center}',
              r'\textbf{Figure.} The left panel plots actual explicit baby counts for the five semiprime inputs in the table. The right panel plots the independently proved exponent $\max\{\kappa,1/2-3\kappa/2\}$ from Theorem~\ref{thm:actual-hh-one-fifth}. The right panel is a lower bound for complete explicit representation construction; it is not a fit to the measurements and not a lower bound for unrestricted factoring.',
              r'\subsection{What the optional hierarchy and modulus changed}',
              r'On all seven $m=1$ covering families, the hierarchy chose one unfiltered group over the same narrowed union. Thus it produced the same baby count as the direct shared baseline and added mask/planning work. This evidence supports the direct unfiltered default. The exact sparse examples in Section~\ref{sec:union-partitions} show where the hierarchy can help, but those examples do not establish sparse occupancy for arbitrary actual covering families.',
              r'\begin{center}\small\begin{tabular}{lrrrr}\toprule Configuration & Rows & Babies & Giants used & Seconds\\\midrule']
    labels = {'full_shared': 'Full shared, $m=1$', 'narrow_shared': 'Narrow shared, $m=1$',
              'narrow_hierarchy': 'Narrow hierarchy, $m=1$',
              'narrow_shared_m30': 'Narrow shared, $m=30$'}
    for key, label in labels.items():
        r = by_case['balanced_48_bit'][key]['result']
        metrics = r['collision']['metrics']
        lines.append('%s & %s & %s & %s & %.6f\\\\' % (
            label, f"{r['coverage']['emitted_row_count']:,}", f"{metrics['baby_entries']:,}",
            f"{metrics['giants_processed']:,}", r['seconds']['total']))
    lines += [r'\bottomrule\end{tabular}\end{center}',
              r'The $m=30$ run uses the same public rule for $m_0$, giving $m_0=24$ and $K=720$. It inspects 2,696 source cells and emits 2,113 rows. It returns through a whole-modulus match after 263 giant rows, so its much shorter elapsed time includes an early-exit advantage. It is not a controlled claim that a different modulus uniformly accelerates full exhaustion.',
              r'\subsection{Storage, costs and reproduction}',
              r'Separate traced calls on $N=100160063$ measured the following Python allocations. Retained allocation includes the returned result and ledger; peak allocation includes transient work. Native-process memory is outside these numbers.',
              r'\begin{center}\small\begin{tabular}{lrr}\toprule Configuration & Retained bytes & Peak bytes\\\midrule']
    for measurement in report['memory']:
        lines.append('%s & %s & %s\\\\' % (
            labels[measurement['configuration']], f"{measurement['retained_traced_bytes']:,}",
            f"{measurement['peak_traced_bytes']:,}"))
    lines += [r'\bottomrule\end{tabular}\end{center}',
              r'The default $(3,5,7,11)$ square flags have 26 payload bytes. Every measured component call records its own build cost and uses $Q=1$; these timings do not silently amortize construction across rows. The JSON ledger charges all inspected source cells, including empty cells removed before lattice reduction, and reports the guard, polynomial stage and exact recovery separately.',
              r'The five independent scripts are listed below. Each accepts \code{--output} and otherwise prints JSON.',
              r'\begin{center}\small\begin{tabular}{ll}',
              r'\code{check_hh_coverage.py} & \code{check_hh_actual_rows.py}\\',
              r'\code{check_hh_partition.py} & \code{check_hh_cover_review.py}\\',
              r'\code{check_hh_cover.py} &',
              r'\end{tabular}\end{center}',
              r'Committed records reside in \code{artifacts/hh-cover/}. The public API and synchronized-main checks are recorded separately in \code{integration.json}. Run \code{render_cover.py} to regenerate this figure and these tables. Source hashes in the verification records identify the checked production modules.']
    (output / 'cover-measurements.tex').write_text('\n\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
