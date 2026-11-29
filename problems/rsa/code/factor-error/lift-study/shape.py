"""Normalize the factor-error geometry and plot the supplied control cases."""

import json
from decimal import Decimal, localcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sinh(x):
    return (x.exp() - (-x).exp()) / 2


def shape_data():
    cases = json.loads((HERE.parent / 'interval-study' / 'cases.json').read_text())
    rows = {}
    with localcontext() as context:
        context.prec = 110
        for key, case in cases.items():
            n = Decimal(case['N'])
            bound = Decimal(2)**1024
            center = n.sqrt()
            lower = max(bound / 2, n / bound)
            span = (center / lower).ln()
            a = span / 2
            row = {
                'log_span': str(span),
                'uniform_lower_ratio_to_parabola': str((a / sinh(a))**2),
                'geometric_midpoint': str((lower * center).sqrt()),
                'midpoint_fraction_of_half_sum_span': str((sinh(a / 2) / sinh(a))**2),
            }
            if 'p' in case:
                p, q = Decimal(case['p']), Decimal(case['q'])
                assert int(case['p']) * int(case['q']) == int(case['N'])
                fraction = (center / p).ln() / span
                normalized_sum = ((p + q)/2 - center) / ((lower + n/lower)/2 - center)
                assert abs(normalized_sum - (sinh(fraction*a)/sinh(a))**2) < Decimal('1e-104')
                row['actual_log_distance_fraction'] = str(fraction)
                row['actual_half_sum_fraction'] = str(normalized_sum)
            rows[key] = row
    return rows


def plot(rows):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import numpy as np
    from matplotlib.ticker import PercentFormatter

    colors = {'19': '#a9502c', '20': '#496aa5', '21': '#087c71'}
    ink = '#152f39'
    plt.rcParams.update({'font.size': 10, 'text.color': ink, 'axes.labelcolor': ink,
                         'xtick.color': ink, 'ytick.color': ink, 'axes.titleweight': 'bold',
                         'font.family': 'DejaVu Sans', 'savefig.facecolor': 'white'})
    fig, (left, right) = plt.subplots(1, 2, figsize=(10.7, 4.8))
    fig.subplots_adjust(left=.095, right=.977, top=.76, bottom=.20, wspace=.30)
    fig.text(.068, .94, 'How log-factor distance maps to half-sum search', fontsize=18, weight='bold')
    fig.text(.068, .865, 'Distance runs from the geometric center √N toward the lower bound for p.', fontsize=11)
    s = np.linspace(0, 1, 501)
    for key, row in rows.items():
        a = float(row['log_span']) / 2
        f = (np.sinh(s*a) / np.sinh(a))**2
        ratio = np.full_like(s, (a/np.sinh(a))**2)
        ratio[1:] = f[1:] / s[1:]**2
        if key == '21':
            left.plot(s, f, color=colors[key], lw=2.5)
        if 'actual_log_distance_fraction' in row:
            x, y = float(row['actual_log_distance_fraction']), float(row['actual_half_sum_fraction'])
            left.scatter([x], [y], s=54, color=colors[key], edgecolor='white', zorder=4)
            left.annotate('Known #'+key, (x,y), xytext=(7,-11), textcoords='offset points', color=colors[key], fontsize=9)
        right.plot(s, 100*(1-ratio), lw=2.5, color=colors[key], label='#'+key)
    left.set_title('Fraction of the half-sum interval', loc='left', fontsize=12, pad=12)
    left.set(xlim=(-.025,1.025), ylim=(-.035,1.035))
    left.set_yticks([0,.25,.5,.75,1]); left.yaxis.set_major_formatter(PercentFormatter(1))
    left.plot([.5,.5,0], [0,.2497286193,.2497286193], color='#7a9295', lw=1.1, ls=(0,(3,3)), zorder=0)
    right.set_title('How far the curve falls below s²', loc='left', fontsize=12, pad=12)
    right.set(xlim=(-.025,1.025), ylim=(-.005,.157))
    right.set_yticks([0,.05,.10,.15]); right.yaxis.set_major_formatter(PercentFormatter(100,decimals=2))
    right.legend(loc='upper right', frameon=False, ncol=1, handlelength=1.5, fontsize=9)
    for ax in (left,right):
        ax.set_xlabel('Fraction of the log-factor distance, s', labelpad=9)
        ax.set_xticks([0,.25,.5,.75,1]); ax.xaxis.set_major_formatter(PercentFormatter(1))
        ax.set_axisbelow(True); ax.grid(axis='y', color='#d9e2e1', linewidth=.7)
        ax.spines[['top','right']].set_visible(False)
        for name in ('bottom','left'):
            ax.spines[name].set_color('#aebdbc')
    fig.savefig(HERE / 'half-sum-error-shape.png', dpi=175)
    plt.close(fig)


if __name__ == '__main__':
    data = shape_data()
    (HERE / 'shape.json').write_text(json.dumps(data,indent=2)+'\n')
    plot(data)
