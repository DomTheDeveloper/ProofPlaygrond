"""Replay the product-only and carry-assisted experiments on the saved panels."""
import csv
import json
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

from carry_math import carryless, column_mask, decode
from public_models import train, predict, scalar_factor, near_center_factor
from combined import earlier_stage

ROOT = Path(__file__).resolve().parent


def load():
    with (ROOT / 'fixtures.csv').open() as f:
        return [{k: int(v) if k in ('N', 'p', 'q', 'bits', 'earlier_public_hit') else v
                 for k, v in r.items()} for r in csv.DictReader(f)]


def main():
    rows = load()
    train_cases = [(r['N'], r['p'].bit_length(), r['N'] ^ carryless(r['p'], r['q']))
                   for r in rows if r['panel'] == 'previous']
    model = train(train_cases)
    (ROOT/'small-model.json').write_text(json.dumps(
        [[a,b,total,ones] for (a,b),(total,ones) in sorted(model.items())])+'\n')
    large = [r for r in rows if r['panel']=='independent']
    assert len({p for r in large for p in (r['p'],r['q'])})==2*len(large)
    folds = {r['id']:i%4 for i,r in enumerate(large)}
    same_width_models = [train([(r['N'],r['p'].bit_length(),
                                 r['N']^carryless(r['p'],r['q']))
                                for r in large if folds[r['id']] != fold])
                         for fold in range(4)]
    stats = defaultdict(list)
    with (ROOT / 'outcomes.csv').open('w') as f:
        columns = ['panel','id','bits','earlier_public','scalar_public','scalar_tests',
                   'learned_public','learned_tests','public_union','carry_exact',
                   'matched_public','earlier_or_scalar','crossfit_public','crossfit_correct','crossfit_exact',
                   'interior_correct','interior_total','learned_candidates',
                   'true_candidates','assisted_tests','assisted_recovered']
        writer = csv.DictWriter(f,columns)
        writer.writeheader()
        for r in rows:
            n,p,q = r['N'],r['p'],r['q']
            width = (n.bit_length()+1)//2
            assert p*q==n and p.bit_length()==q.bit_length()==width
            # Both predictions receive only the public product and the training table.
            guess = predict(n,width,model)
            pub,counts,tried = decode(n,width,[guess])
            scalar,scalar_tests = scalar_factor(n,width)
            near = near_center_factor(n,width,scalar_tests)
            earlier_pair = earlier_stage(n)
            earlier = int(bool(earlier_pair))
            assert earlier == r['earlier_public_hit']
            learned2 = None
            guess2 = None
            if r['panel']=='independent':
                guess2 = predict(n,width,same_width_models[folds[r['id']]])
                learned2 = decode(n,width,[guess2])[0]
            # Make the oracle's full advantage explicit and check it two different ways.
            truth = column_mask(p,q)
            assert truth == n ^ carryless(p,q)
            oracle,oracle_counts,oracle_tried = decode(n,width,[truth])
            assert oracle==tuple(sorted((p,q)))
            assert all(v is None or v==oracle for v in (pub,scalar,near,earlier_pair,learned2))
            interior = (1 << (2*width-2)) - 4  # positions 2,...,2w-3
            item=dict(panel=r['panel'],id=r['id'],bits=r['bits'],earlier_public=earlier,
                      scalar_public=int(bool(scalar)),scalar_tests=scalar_tests,
                      learned_public=int(bool(pub)),learned_tests=tried,
                      public_union=int(bool(earlier or pub or scalar or near)),
                      earlier_or_scalar=int(bool(earlier or scalar)),
                      matched_public=int(bool(near)),crossfit_public=int(bool(learned2)) if guess2 is not None else '',
                      crossfit_correct=interior.bit_count()-((truth^guess2)&interior).bit_count() if guess2 is not None else '',
                      crossfit_exact=int(truth==guess2) if guess2 is not None else '',
                      carry_exact=int(truth==guess),
                      interior_correct=interior.bit_count()-((truth^guess)&interior).bit_count(),
                      interior_total=interior.bit_count(),learned_candidates=counts[guess],
                      true_candidates=oracle_counts[truth],assisted_tests=oracle_tried,
                      assisted_recovered=int(oracle is not None))
            writer.writerow(item)
            stats[(r['panel'],r['bits'])].append(item)
    report = {}
    sum_fields=('earlier_public','scalar_public','learned_public','public_union','carry_exact',
                'interior_correct','interior_total','assisted_recovered','assisted_tests','scalar_tests',
                'matched_public','earlier_or_scalar')
    grouped = list(stats.items())
    for panel in ('previous','fresh','independent'):
        grouped.append(((panel,'all'), [r for (g,b),a in stats.items() if g==panel for r in a]))
    for (panel,bits),items in grouped:
        counts=sorted(r['true_candidates'] for r in items)
        group = {k:sum(r[k] for r in items) for k in sum_fields}
        group.update(n=len(counts),divisor_mean=sum(counts)/len(counts),
                     divisor_median=median(counts),divisor_max=max(counts),
                     divisor_min=min(counts),median_assisted_tests=median(r['assisted_tests'] for r in items),
                     incremental_public=sum(r['public_union']-r['earlier_public'] for r in items))
        group['scalar_exclusive_vs_matched']=sum(r['scalar_public'] and not r['matched_public'] for r in items)
        group['matched_exclusive_vs_scalar']=sum(r['matched_public'] and not r['scalar_public'] for r in items)
        if panel=='independent':
            for name in ('crossfit_public','crossfit_correct','crossfit_exact'):
                group[name]=sum(r[name] for r in items)
            group['crossfit_errors_median']=median(r['interior_total']-r['crossfit_correct'] for r in items)
        report[f'{panel}/{bits}']=group
    (ROOT/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    for key in ('previous/all','fresh/all','independent/all'):
        print(key,report[key])


if __name__=='__main__':
    main()
