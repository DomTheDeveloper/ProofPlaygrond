"""N-only bounded covering search using exact HH rows and union collisions.

Every successful split is verified.  After square handling, complete coverage
and an exhausted certified collision search prove primality.  Failure to find
a suitable base in the declared finite base list is explicitly inconclusive.
Resource caps never turn a partial search into a prime certificate.
"""
from math import gcd, isqrt
from time import perf_counter

from hh_coverage import CoverageLimitError, ceil_nth_root, covering_lambda, generate_cover
from hh_sieve import build_index
from hh_collision import collide
from hh_partition import _merge_intervals


def _ceil_div(a, b):
    return -((-a) // b)


def source_window(row, common_window):
    """Certified index interval from continuous extrema on a public p cell.

    For f(x)=a*N/x+b*x, extrema occur at endpoints or at x²=a*N/b
    when a*b>0.  All comparisons, floors and square roots below are exact.
    The endpoints are public first/last eligible integers, never true factors.
    """
    lo, hi = common_window
    if row.empty_cell:
        return (lo, lo)
    first, last = row.first_p, row.last_p
    a, b, N = row.a, row.b, row.N
    numerators = (a * N + b * first * first, a * N + b * last * last)
    lower = min(_ceil_div(numerators[0], first), _ceil_div(numerators[1], last))
    upper = max(numerators[0] // first, numerators[1] // last)
    if (a * b > 0 and first * first * abs(b) <= abs(a) * N
            <= last * last * abs(b)):
        radicand = 4 * a * b * N
        root = isqrt(radicand)
        root += root * root != radicand
        if a > 0:
            lower = root
        else:
            upper = -root
    start = max(lo, _ceil_div(lower - row.tau, row.step))
    stop = min(hi, (upper - row.tau) // row.step + 1)
    return (start, stop) if start < stop else (lo, lo)


def run(N, request):
    """Return (result, six-part cost record) for solve(N, hh_cover=request).

    Defaults deliberately bound work: 50k rows/intervals/baby positions,
    m<=100k, and at most 65,536 square-flag cells.  Set an individual cap to
    None to remove it explicitly.  No factor, factor interval, or row is an
    input. The finite base list defaults to (2,3,5,7,11).
    """
    started = perf_counter()
    if not isinstance(N, int) or N < 2:
        raise ValueError('require an integer N>=2')
    if not isinstance(request, dict):
        raise TypeError('hh_cover must be a dictionary')
    allowed = {'m', 'm0', 'primes', 'bases', 'max_rows', 'max_intervals',
               'max_babies', 'max_modulus', 'max_index_cells', 'partition',
               'narrow', 'skip_empty'}
    unknown = set(request) - allowed
    if unknown:
        raise ValueError('unknown hh_cover options: ' + ', '.join(sorted(unknown)))
    m = request.get('m', 1)
    if not isinstance(m, int) or m < 1:
        raise ValueError('m must be a positive integer')
    m0 = request.get('m0')
    if m0 is None:
        m0 = max(1, _ceil_div(ceil_nth_root(N, 5), m))
    if not isinstance(m0, int) or m0 < 1:
        raise ValueError('m0 must be a positive integer')
    caps = {name: request.get(name, default) for name, default in
            (('max_rows', 50000), ('max_intervals', 50000), ('max_babies', 50000),
             ('max_modulus', 100000), ('max_index_cells', 65536))}
    if any(value is not None and (not isinstance(value, int) or value < 0)
           for value in caps.values()):
        raise ValueError('resource caps must be nonnegative integers or None')
    bases = tuple(request.get('bases', (2, 3, 5, 7, 11)))
    if any(not isinstance(base, int) for base in bases):
        raise TypeError('bases must be integers')
    primes = tuple(dict.fromkeys(request.get('primes', (3, 5, 7, 11))))
    if any(not isinstance(ell, int) or ell < 3 for ell in primes):
        raise ValueError('prime index entries must be integers >=3')
    # Keep the inexpensive shared-list baseline as the automatic default;
    # the proved union hierarchy is available explicitly for sparse batches.
    mode = request.get('partition', 'unfiltered')
    if mode not in ('hierarchy', 'unfiltered'):
        raise ValueError('partition must be hierarchy or unfiltered')
    narrow, skip_empty = request.get('narrow', True), request.get('skip_empty', True)
    if not isinstance(narrow, bool) or not isinstance(skip_empty, bool):
        raise TypeError('narrow and skip_empty must be booleans')
    times = {name: 0.0 for name in ('precheck', 'build', 'generation', 'adapter',
                                   'narrowing', 'collision_setup', 'guard',
                                   'collision', 'verify')}
    parameters = {'N_bits': N.bit_length(), 'm': m, 'm0': m0, 'K': m * m0,
                  'primes': primes, 'bases': bases, 'caps': caps,
                  'partition': mode, 'narrow': narrow, 'skip_empty': skip_empty}
    attempts = []
    summary = None
    index = None

    def finish(status, *, pair=None, via=None, collision=None, detail=None):
        verify_start = perf_counter()
        if pair is not None:
            pair = tuple(sorted(pair))
            if not (1 < pair[0] <= pair[1] < N and pair[0] * pair[1] == N):
                raise AssertionError('invalid returned split')
        times['verify'] += perf_counter() - verify_start
        total = perf_counter() - started
        result = {'status': status, 'factor_pair': pair, 'via': via,
                  'parameters': parameters, 'coverage': summary,
                  'base_attempts': attempts, 'seconds': {**times, 'total': total},
                  'complete_cover_generated': bool(summary and summary['complete']),
                  'known_factors_used': False,
                  'scope': 'N-only exact covering search with finite base attempts and explicit resource caps; order_search_incomplete and resource_limit are inconclusive'}
        if collision is not None:
            result['collision'] = collision
        if detail is not None:
            result['detail'] = detail
        ledger = {
            'model': 'exact classical integer arithmetic; polynomial kernels retain integer-multiplication cost M_int',
            'parameters': {**parameters, 'R_rows': None if summary is None else summary['emitted_row_count'],
                           'C_source_cells': None if summary is None else summary['unpruned_row_count'],
                           'T_source_intervals': None if summary is None else summary['interval_count'],
                           'Q_distinct_inputs': 1, 'base_attempts': len(attempts)},
            'notation': {'b': 'maximum bit length of N, row data, lattice certificates, endpoints and CRT modulus',
                         'P': 'sum of fresh-prime mask lengths', 'F': 'number of fresh primes',
                         'R': 'generated rows, including work before a resource cap; unavailable partial counts are null',
                         'T': 'constructed geometric source intervals',
                         'C': 'inspected unit-residue/source-interval cells; full cover has phi(m)*T, including skipped empty cells',
                         'J': 'common HH index-window length', 'A': 'attempted bases',
                         'Pmul(d,b)': 'O(M_int(d*(2*b+log(2*d)))+d*(b+log(2*d))^2)'},
            'T_build': {'bound': 'O(sum_ell ell*(log ell)^2) for validated reusable square flags; validation trial divisions are included in this conservative bound',
                        'seconds': times['build']},
            'T_setup': {'bound': 'O((m+C)*b^2+(R+T)*b^3+R*(P+1)*b^2*log(2R)+A*(R*(P+1)*b^2*log(2R)+Pmul(ceil(sqrt(J)),b)*log(2+J)^2+sqrt(J)*b^3)); conservative, including inspected/skipped cells, Gauss rows, masks, exact narrowing, repeated planning and guards; before a cap use C<=m*max_intervals and R<=max_rows when these caps are finite',
                        'seconds': sum(times[k] for k in ('precheck', 'generation', 'adapter', 'narrowing', 'collision_setup', 'guard'))},
            'T_online': {'bound': 'per base: enumeration plus sum_groups O(Pmul(R_g+D_g,b)*log(2+R_g+D_g)^2+(R_g+D_g)*b^3); D<=J and declared preparation units plus candidate bound <=J+1',
                         'seconds': times['collision']},
            'T_verify': {'bound': 'O(A*R*b^2*log(2b)) for possible weighted recoveries, plus exact returned-product checks',
                         'seconds': times['verify']},
            'S_index': {'bound': 'O(sum ell) square-flag payload bytes; no answer table',
                        'payload_bytes': 0 if index is None else index.payload_bytes},
            'S_peak': {'bound': 'O((R+T)*b+R*P+R*b*log(2R)+(R+J+sqrt(J))*b*log(2+R+J)) bits, plus interpreter objects',
                       'python_traced_peak_bytes': None},
            'amortization': {'formula': 'T_build/Q + sum_input(T_setup+T_online+T_verify)/Q; Q counts distinct N',
                             'Q_distinct_inputs': 1, 'recorded_stage_seconds': sum(times.values())},
            'scope': 'No improved factoring exponent or asymptotically efficient general base constructor is claimed. A certified exhaustive search can prove primality; a capped/uncertified search cannot.',
        }
        return result, ledger

    if N == 2:
        times['precheck'] = perf_counter() - started
        return finish('prime', via='two')
    if N % 2 == 0:
        times['precheck'] = perf_counter() - started
        return finish('factor', pair=(2, N // 2), via='even')
    root = isqrt(N)
    if root * root == N:
        times['precheck'] = perf_counter() - started
        return finish('factor', pair=(root, root), via='perfect_square')
    common = gcd(N, m)
    if 1 < common < N:
        times['precheck'] = perf_counter() - started
        return finish('factor', pair=(common, N // common), via='modulus_gcd')
    lam = covering_lambda(N, m, m0)
    J = 2 * lam + 1
    parameters.update(lambda_=lam, J_common_window=J,
                      geometric_intervals_at_least=min(m0, isqrt(N - 1)))
    for name, needed in (('max_modulus', m), ('max_index_cells', sum(primes)),
                         ('max_babies', J),
                         ('max_intervals', min(m0, isqrt(N - 1)))):
        if caps[name] is not None and needed > caps[name]:
            times['precheck'] = perf_counter() - started
            return finish('resource_limit', detail={'budget': name, 'required_at_least': needed,
                                                   'limit': caps[name]})
    times['precheck'] = perf_counter() - started
    t = perf_counter()
    index = build_index(primes)
    times['build'] = perf_counter() - t
    t = perf_counter()
    for ell in primes:
        if N == ell:
            times['precheck'] += perf_counter() - t
            return finish('prime', via='validated_index_prime')
        g = gcd(N, ell)
        if 1 < g < N:
            times['precheck'] += perf_counter() - t
            return finish('factor', pair=(g, N // g), via='fresh_prime_gcd')
    times['precheck'] += perf_counter() - t
    if common != 1:
        return finish('parameter_not_coprime', detail='N divides m; choose a coprime modulus such as m=1')
    t = perf_counter()
    try:
        cover = generate_cover(N, m=m, m0=m0, max_rows=caps['max_rows'],
                               max_intervals=caps['max_intervals'], skip_empty=skip_empty)
    except CoverageLimitError as exc:
        times['generation'] = perf_counter() - t
        return finish('resource_limit', detail=str(exc))
    times['generation'] = perf_counter() - t
    summary = dict(cover.metadata)
    if not cover.rows:
        return finish('prime', via='empty_complete_cover')
    t = perf_counter()
    # The unfiltered comparator does not pay for unused per-row mask arrays.
    row_index = index if mode == 'hierarchy' else build_index(())
    rows = cover.prepare_rows(row_index)
    parameters['mask_primes_used'] = tuple(row_index.flags)
    times['adapter'] = perf_counter() - t
    t = perf_counter()
    windows = tuple(source_window(row, cover.window) for row in cover.rows) if narrow else None
    if windows is not None:
        united = _merge_intervals(sorted(windows))
        summary['narrowing'] = {
            'method': 'exact continuous extrema on public congruence-cell endpoints',
            'empty_index_windows': sum(lo == hi for lo, hi in windows),
            'sum_row_index_positions': sum(hi - lo for lo, hi in windows),
            'union_index_positions': sum(hi - lo for lo, hi in united),
            'maximum_row_window': max((hi - lo for lo, hi in windows), default=0),
        }
    times['narrowing'] = perf_counter() - t
    last_result = None
    for beta in bases:
        result = collide(rows, beta, *cover.window, partition=mode, row_windows=windows)
        last_result = result
        for source, target in (('setup', 'collision_setup'), ('guard', 'guard'),
                               ('collision', 'collision'), ('verify', 'verify')):
            times[target] += result['seconds'][source]
        attempts.append({'beta': beta, 'status': result['status'],
                         'via': result.get('via'), 'guard': result.get('guard'),
                         'baby_entries': result['metrics']['baby_entries'],
                         'giants_processed': result['metrics']['giants_processed']})
        if result['status'] == 'factor':
            return finish('factor', pair=result['factor_pair'],
                          via=result.get('via', 'order_guard_or_base_gcd'), collision=result)
        if result['status'] == 'exhausted':
            # Every prime divisor of a nonsquare composite has a covering row;
            # a certified full collision search cannot exhaust such a witness.
            if result.get('guard', {}).get('status') != 'certified':
                raise AssertionError('prime certification requires a certified guard')
            return finish('prime', via='complete_cover_exhausted', collision=result)
    return finish('order_search_incomplete', collision=last_result,
                  detail='No attempted base supplied the required certificate or a factor; no primality conclusion.')
