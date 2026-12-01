"""JSON-friendly optional batch request used by the atlas solve(N) entry point."""
from time import perf_counter

from hh_batch import build_batch_index, prepare_batch, cost_record as filter_cost
from hh_sieve import prepare


def run(N, request):
    """Return (result, six-part ledger) for an explicitly supplied batch.

    request={'rows': [(a,b,m,sigma), ...], 'window': (start,stop),
             'primes': (3,5), 'mode': 'filter'|'collision', ...}
    Filter options: strategy='aligned'|'raw'|'individual', recover=True.
    Collision options: beta=2, align='auto'|True|False,
    partition=None|'hierarchy'|'unfiltered' (partition uses raw coordinates).
    The rows and window are caller inputs; no global coverage is inferred.
    """
    if not isinstance(request, dict):
        raise TypeError('hh_batch must be a dictionary')
    allowed = {'rows', 'window', 'primes', 'mode', 'strategy', 'recover', 'beta', 'align', 'partition'}
    unknown = set(request) - allowed
    if unknown:
        raise ValueError('unknown hh_batch options: ' + ', '.join(sorted(unknown)))
    specifications = tuple(request['rows'])
    if not specifications or any(len(row) != 4 for row in specifications):
        raise ValueError('hh_batch rows must be nonempty (a,b,m,sigma) records')
    window = tuple(request['window'])
    if len(window) != 2:
        raise ValueError('hh_batch window requires (start,stop)')
    lo, hi = window
    mode = request.get('mode', 'filter')
    if mode not in ('filter', 'collision'):
        raise ValueError('hh_batch mode must be filter or collision')
    start = perf_counter()
    index = build_batch_index(tuple(request.get('primes', (3, 5))))
    build_time = perf_counter() - start
    start = perf_counter()
    rows = tuple(prepare(N, *spec, index=index.residue_index) for spec in specifications)
    prepare_time = perf_counter() - start
    if mode == 'collision':
        from hh_collision import collide, cost_record
        result = collide(rows, request.get('beta', 2), lo, hi,
                         align=request.get('align', 'auto'),
                         partition=request.get('partition'))
        ledger = cost_record(rows, result, build_seconds=build_time)
        ledger['T_setup']['source_row_preparation_seconds'] = prepare_time
        ledger['T_setup']['seconds'] += prepare_time
        ledger['T_setup']['bound'] += '; source-row preparation charged using hh_sieve bounds'
        ledger['amortization']['seconds_per_distinct_input'] += prepare_time
        ledger['S_index']['square_flag_payload_bytes'] = index.residue_index.payload_bytes
        result['mode'] = mode
        result['scope'] = 'exact collision search on supplied rows/window; small_order requires another beta; exhausted does not certify primality'
        return result, ledger
    start = perf_counter()
    plan = prepare_batch(rows, lo, hi, index=index,
                         strategy=request.get('strategy', 'aligned'))
    setup_time = prepare_time + perf_counter() - start
    start = perf_counter()
    batch = plan.scan()
    query_time = perf_counter() - start
    start = perf_counter()
    hits = []
    attempted = 0
    if request.get('recover', True):
        for row_id, candidate, pair in batch.recover():
            attempted += 1
            if pair:
                hits.append({'row': row_id, 'i': candidate.index,
                             'weighted_sum': candidate.u, 'factor_pair': pair})
    verify_time = perf_counter() - start
    result = {
        'mode': mode, 'strategy': plan.strategy, 'window': (lo, hi),
        'statistics': batch.statistics(), 'recovery_attempts': attempted,
        'rows': [{'a': row.a, 'b': row.b, 'm': row.m, 'sigma': row.sigma,
                  'tau': row.tau, 'step': row.step, 'phase': plan.phases[j],
                  'group_slice': batch.row_slices[j]} for j, row in enumerate(rows)],
        'groups': [{'row_ids': group.row_ids, 'shifted_intervals': group.intervals,
                    'shifted_indices': batch.group_indices[j]}
                   for j, group in enumerate(plan.groups)],
        'factor_hits': hits,
        'scope': 'complete shared local filtering on supplied finite windows; row slices avoid expanding all candidate incidences',
    }
    ledger = filter_cost(plan, batch, elapsed={'build': build_time, 'setup': setup_time,
                                              'query': query_time, 'verify': verify_time})
    ledger['T_verify']['attempted_candidates'] = attempted
    ledger['T_verify']['executed'] = bool(request.get('recover', True))
    return result, ledger
