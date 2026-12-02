"""Fixed small exact-count experiment. By Dom the Developer.

Adjacent summatory cancellation reduces to proper-divisor contributions.
Counts only on the declared 140-input suite; no arbitrary-target interface,
factor output, recovery routine, or cryptographic-size evaluation.
"""
from array import array
from datetime import datetime, timezone
import gc
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
import platform
import sys
from time import perf_counter_ns
import tracemalloc

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASELINE_PATH = ROOT / 'reference/scalar/scalar_experiment.py'
BASELINE_SHA256 = '75822b7a430afc4b0e8b7d274ed7e3fe1d0305d682389e18e4b29695e9691f67'
MODULI = tuple(range(1, 256, 2)) + (
    257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507,
    99991, 1022117, 16777207)
COUNTERS = (
    'calls', 'base_hits', 'cache_hits', 'computed_nonbase_states',
    'group_visits', 'nonzero_blocks', 'zero_blocks', 'represented_terms',
    'quotient_divisions', 'endpoint_products', 'endpoint_equality_checks',
    'root_divisibility_checks', 'lookup_search_comparisons',
    'lookup_equality_comparisons', 'insertion_search_comparisons',
    'insertion_equality_comparisons', 'memo_pair_shifts',
    'memo_integer_field_shifts', 'memo_inserted_integer_fields', 'max_depth')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DirectCounter:
    """Sorted uint64 key/value vectors, with comparison and shift accounting."""
    __slots__ = ('root', 'keys', 'values') + COUNTERS

    def __init__(self, n):
        if n not in MODULI:
            raise ValueError('Fixed bounded suite only')
        self.root = n
        self.keys = array('Q', [1])
        self.values = array('Q', [1])
        assert self.keys.itemsize == self.values.itemsize == 8
        for name in COUNTERS:
            setattr(self, name, 0)

    def _lower_bound(self, n, inserting=False):
        lo, hi, comparisons = 0, len(self.keys), 0
        while lo < hi:
            middle = (lo + hi) // 2
            comparisons += 1
            if self.keys[middle] < n:
                lo = middle + 1
            else:
                hi = middle
        if inserting:
            self.insertion_search_comparisons += comparisons
        else:
            self.lookup_search_comparisons += comparisons
        return lo

    def _evaluate(self, n, depth=1):
        self.calls += 1
        self.max_depth = max(self.max_depth, depth)
        self.root_divisibility_checks += 1
        assert 1 <= n <= self.root and self.root % n == 0
        if n == 1:
            self.base_hits += 1
            return 1
        index = self._lower_bound(n)
        if index < len(self.keys):
            self.lookup_equality_comparisons += 1
            if self.keys[index] == n:
                self.cache_hits += 1
                return self.values[index]
        value, left = n, 2
        while left <= n:
            q = n // left
            right = n // q
            self.group_visits += 1
            self.quotient_divisions += 2
            self.endpoint_products += 1
            self.endpoint_equality_checks += 1
            self.represented_terms += right - left + 1
            if q * right == n:
                self.nonzero_blocks += 1
                value -= self._evaluate(q, depth + 1)
            else:
                self.zero_blocks += 1
            left = right + 1
        assert 0 < value <= n < (1 << 64)
        # Recursive insertions invalidate the original search position.
        index = self._lower_bound(n, inserting=True)
        if index < len(self.keys):
            self.insertion_equality_comparisons += 1
            assert self.keys[index] != n
        shifted = len(self.keys) - index
        self.memo_pair_shifts += shifted
        self.memo_integer_field_shifts += 2 * shifted
        self.keys.insert(index, n)
        self.values.insert(index, value)
        self.memo_inserted_integer_fields += 2
        self.computed_nonbase_states += 1
        return value

    def counters(self):
        return {name: getattr(self, name) for name in COUNTERS}


def divisor_count(n):
    """Small independent verification only; emits no divisor or factor list."""
    m = isqrt(n)
    pairs = sum(n % k == 0 for k in range(1, m + 1))
    return 2 * pairs - (m * m == n)


def check_direct_structure(memo, cold):
    began = perf_counter_ns()
    keys = memo.keys
    assert keys[0] == memo.values[0] == 1
    assert all(keys[i] < keys[i+1] for i in range(len(keys)-1))
    assert all(memo.root % k == 0 for k in keys)
    divisor_states = divisor_count(memo.root)
    assert len(keys) == divisor_states
    expected_groups = sum(isqrt(k) + k // (isqrt(k)+1) - 1 for k in keys)
    expected_nonzero = sum(divisor_count(k)-1 for k in keys)
    expected_terms = sum(k-1 for k in keys)
    assert cold['computed_nonbase_states'] == len(keys)-1
    assert cold['group_visits'] == expected_groups
    assert cold['nonzero_blocks'] == expected_nonzero
    assert cold['calls'] == expected_nonzero+1
    assert cold['represented_terms'] == expected_terms
    assert cold['zero_blocks'] + cold['nonzero_blocks'] == cold['group_visits']
    assert cold['quotient_divisions'] == 2*cold['group_visits']
    assert cold['endpoint_products'] == cold['endpoint_equality_checks'] == cold['group_visits']
    assert cold['memo_integer_field_shifts'] == 2*cold['memo_pair_shifts']
    assert cold['memo_inserted_integer_fields'] == 2*(len(keys)-1)
    return {'status': 'passed', 'memo_states': len(keys),
            'independently_counted_divisor_states': divisor_states,
            'expected_group_visits': expected_groups,
            'expected_nonzero_blocks': expected_nonzero,
            'expected_represented_terms': expected_terms,
            'elapsed_ns': perf_counter_ns()-began,
            'scope': 'Postconstruction sorted uniqueness, divisor-state completeness by independent small divisor counting, exact floor-quotient group formula, nonzero/call/cardinality and instrumentation identities. No factor values are logged.'}


def direct_construct(n):
    began = perf_counter_ns()
    memo = DirectCounter(n)
    constructed = perf_counter_ns()
    answer = memo._evaluate(n)
    finished = perf_counter_ns()
    return memo, answer, {'T_initialization': constructed-began,
                          'T_cold_count_and_memo_construction': finished-constructed,
                          'T_first_answer': finished-began}


def baseline_construct(n, baseline):
    began = perf_counter_ns()
    b, exponent = baseline.threshold(n)
    threshold_done = perf_counter_ns()
    prefix, base = baseline.build_base(b)
    base_done = perf_counter_ns()
    left = baseline.RootCache(n, b, prefix)
    right = baseline.RootCache(n-1, b, prefix)
    caches_done = perf_counter_ns()
    answer, s_n, s_previous, query = baseline.query_pair(left, right)
    finished = perf_counter_ns()
    record = {'B': b, 'threshold_power_exponent': exponent,
              'S_N': s_n, 'S_N_minus_1': s_previous, 'base': base,
              'cold_root_N': left.counters(),
              'cold_root_N_minus_1': right.counters(),
              'retained_core_payload_bytes': 8*(len(prefix)+len(left.values)+len(right.values)),
              'diagnostic_payload_bytes': 8*(len(left.groups_by_index)+len(right.groups_by_index)),
              'time_ns': {'T_threshold': threshold_done-began,
                          'T_base_including_return': base_done-threshold_done,
                          'T_both_cache_allocations': caches_done-base_done,
                          'T_both_queries_including_return': finished-caches_done,
                          'query_internal': query,
                          'T_first_answer': finished-began}}
    return left, right, answer, record


def run_case(n, case_index, baseline):
    began = perf_counter_ns()
    order = ['direct', 'summatory'] if case_index % 2 == 0 else ['summatory', 'direct']
    for method in order:
        if method == 'direct':
            memo, answer, direct_times = direct_construct(n)
            direct_cold = memo.counters()
        else:
            left, right, old_answer, old = baseline_construct(n, baseline)
    # Both fresh constructors have finished before any reference is consulted.
    structure = check_direct_structure(memo, direct_cold)
    reference = baseline.histogram_reference(n)
    start = perf_counter_ns()
    assert answer == old_answer
    if reference['status'] == 'completed':
        assert answer == reference['count']
        status = 'verified'
    else:
        status = 'computed_but_reference_budget_incomplete'
    comparison_ns = perf_counter_ns()-start
    # One warm reuse is reported separately, after the cold validation.
    start = perf_counter_ns()
    assert memo._evaluate(n) == answer
    warm_direct_ns = perf_counter_ns()-start
    warm_answer, _, _, warm_old = baseline.query_pair(left, right)
    assert warm_answer == answer
    warm_delta = {k: getattr(memo,k)-direct_cold[k] for k in COUNTERS if k != 'max_depth'}
    direct_times.update(T_structure_verify=structure['elapsed_ns'],
                        T_histogram_reference=reference['elapsed_ns'],
                        T_pair_and_scalar_comparison=comparison_ns,
                        T_warm_query=warm_direct_ns,
                        T_first_validated_answer=(direct_times['T_first_answer']+
                            structure['elapsed_ns']+reference['elapsed_ns']+comparison_ns)
                            if status == 'verified' else None)
    old['time_ns'].update(T_histogram_reference=reference['elapsed_ns'],
                         T_pair_and_scalar_comparison=comparison_ns,
                         warm_root_query=warm_old,
                         T_first_validated_answer=(old['time_ns']['T_first_answer']+
                             reference['elapsed_ns']+comparison_ns)
                             if status == 'verified' else None)
    return {'N': n, 'input_bits': n.bit_length(), 'constructor_order': order,
            'status': status, 'count': answer,
            'direct': {'cold_counters': direct_cold, 'time_ns': direct_times,
                       'memo_states_including_preseeded_one': len(memo.keys),
                       'retained_core_payload_bytes': memo.keys.itemsize*len(memo.keys)
                           +memo.values.itemsize*len(memo.values),
                       'canceled_original_terms': direct_cold['represented_terms']-direct_cold['nonzero_blocks'],
                       'structure_verification': structure,
                       'warm_counter_deltas': warm_delta},
            'summatory_baseline': old, 'histogram_reference': reference,
            'baseline_to_direct_first_answer_ratio': old['time_ns']['T_first_answer']/direct_times['T_first_answer'],
            'histogram_to_direct_first_answer_ratio': reference['elapsed_ns']/direct_times['T_first_answer']
                if status == 'verified' else None,
            'physical_case_wall_ns': perf_counter_ns()-began}


def allocation_probe(n, expected, baseline, method):
    gc.collect()
    tracemalloc.start()
    began = perf_counter_ns()
    if method == 'direct':
        memo, answer, timed = direct_construct(n)
    else:
        left, right, answer, record = baseline_construct(n, baseline)
    assert answer == expected
    current, peak = tracemalloc.get_traced_memory()
    elapsed = perf_counter_ns()-began
    tracemalloc.stop()
    out = {'method': method, 'N': n, 'answer': answer,
           'current_traced_python_bytes': current,
           'peak_traced_python_bytes': peak,
           'elapsed_with_tracing_ns': elapsed,
           'scope': 'Fresh method initialization, complete cold construction/query, returned timing/diagnostic records and final scalar comparison. Method state remains alive at reading. Histogram and independent structural verification are outside this trace; preexisting batch records, interpreter/imports and expected scalar also predate tracing. Python traced allocations, not RSS or native totals. Traced timing includes instrumentation overhead.'}
    if method == 'direct':
        out.update(cold_counters=memo.counters(), memo_states=len(memo.keys),
                   retained_core_payload_bytes=16*len(memo.keys))
    else:
        out.update(B=record['B'], retained_core_payload_bytes=record['retained_core_payload_bytes'],
                   diagnostic_payload_bytes=record['diagnostic_payload_bytes'],
                   root_cache_lengths=[len(left.values),len(right.values)],
                   cold_root_N=record['cold_root_N'],
                   cold_root_N_minus_1=record['cold_root_N_minus_1'])
    return out


def main():
    if len(sys.argv) != 1:
        raise SystemExit('Fixed 140 small inputs only; no arguments accepted.')
    began = perf_counter_ns()
    created = datetime.now(timezone.utc).isoformat()
    assert digest(BASELINE_PATH) == BASELINE_SHA256
    import_start = perf_counter_ns()
    spec = importlib.util.spec_from_file_location('frozen_summatory_scalar', BASELINE_PATH)
    baseline = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(baseline)
    baseline_import_ns = perf_counter_ns()-import_start
    assert tuple(baseline.MODULI) == MODULI
    cases_start = perf_counter_ns()
    cases = []
    for i, n in enumerate(MODULI):
        case = run_case(n, i, baseline)
        cases.append(case)
        if n >= 99991:
            print(json.dumps({'N':n, 'status':case['status'], 'count':case['count'],
                              'direct_first_ns':case['direct']['time_ns']['T_first_answer'],
                              'baseline_first_ns':case['summatory_baseline']['time_ns']['T_first_answer'],
                              'histogram_ns':case['histogram_reference']['elapsed_ns']}),flush=True)
    cases_ns = perf_counter_ns()-cases_start
    memory_start = perf_counter_ns()
    memory = [allocation_probe(cases[-1]['N'], cases[-1]['count'], baseline, method)
              for method in ('direct','summatory')]
    memory_ns = perf_counter_ns()-memory_start
    assert digest(BASELINE_PATH) == BASELINE_SHA256
    totals = {name: sum(c['direct']['cold_counters'][name] for c in cases)
              for name in COUNTERS if name != 'max_depth'}
    totals.update(moduli=len(cases),
                  verified_cases=sum(c['status']=='verified' for c in cases),
                  memo_states_including_preseeded_ones=sum(c['direct']['memo_states_including_preseeded_one'] for c in cases),
                  canceled_original_terms=sum(c['direct']['canceled_original_terms'] for c in cases),
                  histogram_source_visits=sum(c['histogram_reference']['source_visits'] for c in cases),
                  histogram_products=sum(c['histogram_reference']['correlation_products'] for c in cases))
    baseline_totals = {
        'base_divisor_subtractions':sum(c['summatory_baseline']['base']['divisor_subtraction_updates'] for c in cases),
        'base_prefix_additions':sum(c['summatory_baseline']['base']['prefix_additions'] for c in cases)}
    for name in ('calls','base_hits','cache_hits','memo_entries','group_visits'):
        baseline_totals[name]=sum(c['summatory_baseline'][root][name] for c in cases
                                 for root in ('cold_root_N','cold_root_N_minus_1'))
    before_assembly_ns = perf_counter_ns()-began
    result = {
        'title':'Cancellation before construction: fixed scalar experiment',
        'author':'Dom the Developer', 'created_at_utc':created,
        'status':'passed_with_declared_scope' if totals['verified_cases']==len(cases) else 'partial_reference_verification',
        'python':platform.python_version(), 'platform':platform.platform(),
        'moduli':list(MODULI), 'modulus_count':len(cases), 'maximum_input_bits':24,
        'correctness_runs':1,
        'direct_algorithm':'For n>1 start value=n and traverse n-floor quotient blocks from l=2: q=n//l, r=n//q. If q*r==n subtract the recursively memoized count at q. Advance l=r+1. Base count at1 is1.',
        'constructor_inputs':'N alone from the fixed suite. Neither constructor receives factors, prime labels, prior counts or reference outputs. Both complete before the independent histogram is built. No historical answer file is loaded.',
        'memo_model':'Two sorted uint64 vectors initialized to key1/value1. Custom binary search counts comparisons. Recursive insertion requires a new counted lower_bound search. Both inserted fields and shifted fields are counted. No hash memoization or uncharged lookup structure.',
        'scope':'Bounded mathematical count experiment, not a new general factoring method. Adjacent cancellation exposes proper-divisor contributions. No factor list/output, recovery routine, arbitrary-target CLI, or cryptographic-size evaluation.',
        'cost_model':'Each cold first-answer timer begins before method initialization and ends after the answer returns. The direct cold phase builds its memo while counting; the baseline includes its fresh threshold/base/both caches/both queries. Import/interpreter startup, input-list construction, receipt serialization and postanswer diagnostics are excluded from per-case cold times; the measured baseline import is reported separately.',
        'validation_model':'A fresh independent N-only histogram is built once after both constructors on each N. The same full reference time and pair/scalar-comparison time are charged to each hypothetical validated answer. Direct-specific structural checks are additionally charged to the direct validated answer. Physical batch totals include the histogram once. Every retained reference must complete to claim verification.',
        'paired_order':'One observation per method per fixed N. Order alternates direct-first/summatory-first by case index (70 cases each). This counterbalances order only; it is not a repeated or randomized performance study.',
        'independence':'140 distinct fixed odd inputs, not random RSA samples. Two algorithms, a shared reference, one warm reuse and two memory probes do not add independent inputs.',
        'counter_scope':'Counts describe source-level logical operations. Group lengths account for original summation terms without iterating those terms. Comparisons, field shifts and divisions are explicit but do not cover all Python bytecodes, allocations, function overhead, or arithmetic bit costs. The preseeded1 state is included in retained state counts; only nonbase insertions enter inserted-field counters.',
        'representation_scope':'The small declared suite fits uint64 memo and baseline arrays; the histogram uses uint32. This fixed implementation is not an arbitrary-size integer algorithm. Keys/values remain internal; no factor or divisor values are logged.',
        'memory_scope':'Array payloads count8bytes per retained field, excluding container headers, capacity slack, counters, recursion and metadata. Separate fresh largest-input traces include method diagnostics but exclude histogram and structure-verification allocations. They are not process RSS or a complete run peak.',
        'warm_scope':'One reuse of the same retained count caches after validation. It is separate from cold timings. An unchanged scalar can simply be retained; warm timing does not transfer preprocessing to a different N.',
        'direct_operation_totals':totals, 'fresh_baseline_operation_totals':baseline_totals,
        'timing_summary':{
            'direct_faster_than_fresh_baseline_cases':sum(c['direct']['time_ns']['T_first_answer']<c['summatory_baseline']['time_ns']['T_first_answer'] for c in cases),
            'direct_faster_than_histogram_cases':sum(c['status']=='verified' and c['direct']['time_ns']['T_first_answer']<c['histogram_reference']['elapsed_ns'] for c in cases)},
        'memory_probes':memory,
        'timings_ns':{'baseline_module_import':baseline_import_ns,
                      'all_main_cases_including_both_methods_reference_structure_and_warm':cases_ns,
                      'both_separate_allocation_probes':memory_ns,
                      'all_work_before_result_assembly':before_assembly_ns},
        'timing_boundary':'Nested measurements; do not sum nested stage totals. Overall boundary excludes result dictionary assembly, JSON encoding and writing. Main cases include diagnostics/warm work beyond the reported first answers.',
        'source_sha256':{'experiment/cancellation_experiment.py':digest(Path(__file__)),
                         'reference/scalar/scalar_experiment.py':BASELINE_SHA256},
        'factor_recovery_trials':0,'cryptographic_size_evaluations':0,
        'cases':cases}
    output=HERE/'cancellation-results.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'], 'moduli':len(cases),
                      'direct_operation_totals':totals,
                      'timing_summary':result['timing_summary'],
                      'memory_peak_bytes':{x['method']:x['peak_traced_python_bytes'] for x in memory},
                      'timings_ns':result['timings_ns'],
                      'results_bytes':output.stat().st_size},indent=2),flush=True)


if __name__ == '__main__':
    main()
