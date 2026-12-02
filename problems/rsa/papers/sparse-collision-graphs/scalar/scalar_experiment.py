"""Fixed small summatory-totient experiment. By Dom the Developer.

No factorization, factor recovery, inverse-candidate scan, arbitrary-target CLI,
or cryptographic-size input. All scalar construction inputs are N alone.
"""
from array import array
from datetime import datetime, timezone
import gc
import hashlib
import json
from pathlib import Path
import platform
import sys
from time import perf_counter_ns
import tracemalloc

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MODULI = tuple(range(1, 256, 2)) + (
    257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507,
    99991, 1022117, 16777207)
HISTOGRAM_BYTE_BUDGET = 128*1024*1024
HISTOGRAM_TIME_BUDGET_NS = 60_000_000_000
CHECK_INTERVAL = 1 << 18
PRIOR_GRAPH = ROOT/'experiment/sparse-diagram-results.json'
PRIOR_GRAPH_HASH = '34ac562d6f1c287d07c4c9bbb892d0b563c61eacc035d4a2794f198069449b9a'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def threshold(n):
    if n not in MODULI: raise ValueError('Fixed bounded inputs only')
    exponent = (2*n.bit_length()+2)//3
    return min(n, 1 << exponent), exponent


def build_base(b):
    began = perf_counter_ns()
    start = perf_counter_ns(); phi = array('Q', range(b+1))
    initialization_ns = perf_counter_ns()-start
    assert phi.itemsize == 8
    start = perf_counter_ns(); updates = 0
    for d in range(1, b+1):
        finalized = phi[d]
        for multiple in range(2*d, b+1, d):
            phi[multiple] -= finalized
            updates += 1
    divisor_ns = perf_counter_ns()-start
    start = perf_counter_ns(); prefix = array('Q', [0])*(b+1); total = 0
    for j in range(1, b+1):
        total += phi[j]; prefix[j] = total
    prefix_ns = perf_counter_ns()-start
    del phi
    return prefix, {'initial_phi_entries': b+1, 'divisor_outer_visits': b,
                    'divisor_subtraction_updates': updates,
                    'prefix_additions': b, 'prefix_entries': b+1,
                    'base_payload_bytes_retained': prefix.itemsize*len(prefix),
                    'two_base_array_payload_bytes_during_build': 2*prefix.itemsize*len(prefix),
                    'time_ns': {'T_phi_initialization': initialization_ns,
                                'T_divisor_subtractions': divisor_ns,
                                'T_prefix_sums': prefix_ns,
                                'T_base_total': perf_counter_ns()-began}}


class RootCache:
    """A separate direct array for one root's quotient set; no hash memoization."""
    __slots__ = ('root', 'base_bound', 'prefix', 'values', 'groups_by_index',
                 'calls', 'base_hits', 'cache_hits', 'memo_entries',
                 'group_visits', 'weighted_k_terms', 'max_depth',
                 'cache_index_divisions', 'index_fixed_point_checks')

    def __init__(self, root, b, prefix):
        self.root = root; self.base_bound = b; self.prefix = prefix
        length = root//(b+1)+1
        self.values = array('Q', [0])*length
        self.groups_by_index = array('Q', [0])*length
        self.calls = self.base_hits = self.cache_hits = self.memo_entries = 0
        self.group_visits = self.weighted_k_terms = self.max_depth = 0
        self.cache_index_divisions = self.index_fixed_point_checks = 0

    def evaluate(self, n, depth=1):
        self.calls += 1
        if depth > self.max_depth: self.max_depth = depth
        if n <= self.base_bound:
            self.base_hits += 1
            return self.prefix[n]
        index = self.root//n; self.cache_index_divisions += 1
        assert 0 < index < len(self.values)
        assert self.root//index == n
        self.index_fixed_point_checks += 1
        existing = self.values[index]
        if existing:
            self.cache_hits += 1
            return existing
        value = n*(n+1)//2; left = 2; groups = 0
        while left <= n:
            q = n//left; right = n//q
            value -= (right-left+1)*self.evaluate(q, depth+1)
            self.group_visits += 1; groups += 1
            self.weighted_k_terms += right-left+1
            left = right+1
        assert 0 < value < (1 << 64)
        self.values[index] = value; self.groups_by_index[index] = groups
        self.memo_entries += 1
        return value

    def counters(self):
        return {name: getattr(self, name) for name in (
            'calls', 'base_hits', 'cache_hits', 'memo_entries', 'group_visits',
            'weighted_k_terms', 'max_depth', 'cache_index_divisions',
            'index_fixed_point_checks')}

    def summary(self):
        entries = [{'quotient': self.root//i, 'index': i, 'S_quotient': value,
                    'group_visits': self.groups_by_index[i]}
                   for i, value in enumerate(self.values) if value]
        assert len(entries) == self.memo_entries
        assert sum(item['group_visits'] for item in entries) == self.group_visits
        return {'root': self.root, 'cache_length': len(self.values),
                'cache_payload_bytes': self.values.itemsize*len(self.values),
                'diagnostic_group_array_payload_bytes':
                    self.groups_by_index.itemsize*len(self.groups_by_index),
                'memoized_quotients_above_B': entries, **self.counters()}


def query_pair(left, right):
    start = perf_counter_ns()
    a_start = perf_counter_ns(); a = left.evaluate(left.root)
    a_ns = perf_counter_ns()-a_start
    b_start = perf_counter_ns(); b = right.evaluate(right.root)
    b_ns = perf_counter_ns()-b_start
    subtraction_start = perf_counter_ns(); answer = a-b
    subtraction_ns = perf_counter_ns()-subtraction_start
    return answer, a, b, {'T_S_N': a_ns, 'T_S_N_minus_1': b_ns,
                         'T_difference': subtraction_ns,
                         'T_root_query_total': perf_counter_ns()-start}


def histogram_reference(n):
    """Independent O(N) arithmetic reference, with explicit finite budgets."""
    began = perf_counter_ns(); itemsize = array('I').itemsize
    required = itemsize*n
    info = {'status': 'running', 'element_bytes': itemsize,
            'histogram_payload_bytes': required, 'source_visits': 0,
            'correlation_products': 0, 'budget_clock_checks': 0,
            'byte_budget': HISTOGRAM_BYTE_BUDGET,
            'time_budget_ns': HISTOGRAM_TIME_BUDGET_NS}
    if itemsize != 4 or required > HISTOGRAM_BYTE_BUDGET:
        info['status'] = 'memory_budget_exceeded'
        info['elapsed_ns'] = perf_counter_ns()-began
        return info
    try:
        histogram = array('I', [0])*n
        for x in range(n):
            histogram[x*x % n] += 1
            if (x+1) % CHECK_INTERVAL == 0:
                info['budget_clock_checks'] += 1
                if perf_counter_ns()-began > HISTOGRAM_TIME_BUDGET_NS:
                    info.update(status='time_budget_exceeded', source_visits=x+1,
                                elapsed_ns=perf_counter_ns()-began)
                    return info
        info['source_visits'] = n
        previous = histogram[-1]; answer = 0
        for t, current in enumerate(histogram):
            answer += current*previous; previous = current
            if (t+1) % CHECK_INTERVAL == 0:
                info['budget_clock_checks'] += 1
                if perf_counter_ns()-began > HISTOGRAM_TIME_BUDGET_NS:
                    info.update(status='time_budget_exceeded', correlation_products=t+1,
                                elapsed_ns=perf_counter_ns()-began)
                    return info
        info.update(status='completed', count=answer, correlation_products=n)
        del histogram
    except MemoryError:
        info['status'] = 'allocation_failed'
    info['elapsed_ns'] = perf_counter_ns()-began
    return info


def run_case(n):
    began = perf_counter_ns(); start = perf_counter_ns()
    b, exponent = threshold(n); setup_ns = perf_counter_ns()-start
    prefix, base = build_base(b)
    start = perf_counter_ns()
    left = RootCache(n, b, prefix); right = RootCache(n-1, b, prefix)
    caches_ns = perf_counter_ns()-start
    answer, s_n, s_previous, query_times = query_pair(left, right)
    cold_left = left.summary(); cold_right = right.summary()
    # One explicitly warm reuse, never substituted for a fresh first-answer cost.
    warm_answer, _, _, warm_times = query_pair(left, right)
    assert warm_answer == answer
    warm_delta = {
        'N': {key: value-cold_left[key] for key, value in left.counters().items()
              if key != 'max_depth'},
        'N_minus_1': {key: value-cold_right[key] for key, value in right.counters().items()
                      if key != 'max_depth'}}
    reference = histogram_reference(n)
    start = perf_counter_ns()
    if reference['status'] == 'completed':
        assert answer == reference['count']
        status = 'verified'
    else: status = 'computed_but_reference_budget_incomplete'
    comparison_ns = perf_counter_ns()-start
    construction = setup_ns+base['time_ns']['T_base_total']+caches_ns
    first = construction+query_times['T_root_query_total']
    return {'N': n, 'input_bits': n.bit_length(), 'B': b,
            'threshold_power_exponent': exponent, 'count': answer,
            'S_N': s_n, 'S_N_minus_1': s_previous, 'status': status,
            'base': base, 'cold_root_N': cold_left, 'cold_root_N_minus_1': cold_right,
            'warm_counter_deltas': warm_delta, 'histogram_reference': reference,
            'retained_index': {
                'base_prefix_entries': len(prefix),
                'root_N_cache_entries_allocated': len(left.values),
                'root_N_minus_1_cache_entries_allocated': len(right.values),
                'core_payload_bytes': prefix.itemsize*len(prefix)
                    +left.values.itemsize*len(left.values)+right.values.itemsize*len(right.values),
                'diagnostic_group_array_bytes': left.groups_by_index.itemsize*len(left.groups_by_index)
                    +right.groups_by_index.itemsize*len(right.groups_by_index)},
            'time_ns': {'T_threshold_setup': setup_ns,
                        'T_base_total': base['time_ns']['T_base_total'],
                        'T_both_root_cache_allocation': caches_ns,
                        'cold_root_query': query_times,
                        'warm_root_query': warm_times,
                        'T_prequery_construction': construction,
                        'T_first_answer': first,
                        'T_histogram_reference': reference['elapsed_ns'],
                        'T_scalar_comparison': comparison_ns,
                        'T_first_validated_answer':
                            first+reference['elapsed_ns']+comparison_ns if status == 'verified' else None,
                        'T_physical_case_wall': perf_counter_ns()-began,
                        'same_root_cache_amortization_projection': {
                            str(q): (first+(q-1)*warm_times['T_root_query_total'])/q
                            for q in (1, 10, 100)}},
            'histogram_to_scalar_first_answer_ratio': reference['elapsed_ns']/first
                if status == 'verified' else None}


def memory_probe(n, expected):
    gc.collect(); tracemalloc.start(); began = perf_counter_ns()
    b, _ = threshold(n); prefix, base = build_base(b)
    left = RootCache(n, b, prefix); right = RootCache(n-1, b, prefix)
    answer, _, _, _ = query_pair(left, right)
    assert answer == expected
    current, peak = tracemalloc.get_traced_memory()
    elapsed = perf_counter_ns()-began; tracemalloc.stop()
    return {'N': n, 'B': b, 'answer': answer,
            'current_traced_python_bytes': current, 'peak_traced_python_bytes': peak,
            'elapsed_with_tracing_ns': elapsed,
            'base_prefix_entries': len(prefix), 'root_cache_lengths': [len(left.values), len(right.values)],
            'root_memo_entries': [left.memo_entries, right.memo_entries],
            'root_group_visits': [left.group_visits, right.group_visits],
            'divisor_subtraction_updates': base['divisor_subtraction_updates'],
            'scope': 'Fresh threshold, divisor-sieve base, prefix sums, both separate root cache arrays, diagnostic group arrays, cold recursive queries and final count comparison. Prefix/cache arrays remain alive at the reading; the temporary phi array has been released. No histogram is allocated in this tracing window. Earlier records, independently verified reference scalar, imports and interpreter allocations exist outside tracing. Python traced allocations, not RSS or native totals. Reuses the largest fixed input.'}


def main():
    if len(sys.argv) != 1: raise SystemExit('Fixed 140 small inputs only; no arguments accepted.')
    created = datetime.now(timezone.utc).isoformat(); began = perf_counter_ns()
    cases = []
    for n in MODULI:
        case = run_case(n); cases.append(case)
        if n >= 99991:
            print(json.dumps({'N': n, 'status': case['status'], 'B': case['B'],
                              'count': case['count'], 'first_answer_ns': case['time_ns']['T_first_answer'],
                              'histogram_ns': case['time_ns']['T_histogram_reference']}), flush=True)
    main_ns = perf_counter_ns()-began
    # Prior graph data are read only after all new construction/verification.
    assert sha(PRIOR_GRAPH) == PRIOR_GRAPH_HASH
    prior = json.loads(PRIOR_GRAPH.read_text()); graph_cases = {c['N']: c for c in prior['cases']}
    comparisons = []
    for n in (253, 64507):
        current = next(c for c in cases if c['N'] == n); old = graph_cases[n]
        assert current['count'] == old['reference_count']
        comparisons.append({'N': n, 'count': current['count'],
                            'new_scalar_first_answer_ns': current['time_ns']['T_first_answer'],
                            'prior_sparse_graph_first_answers_ns': {
                                row['order']: row['time_ns']['T_first_answer'] for row in old['orders']},
                            'scope': 'Different retained runs and implementations. Historical graph first-answer times include graph construction, while the new task returns a scalar. This is context, not a paired speed benchmark.'})
    memory_start = perf_counter_ns()
    memory = memory_probe(cases[-1]['N'], cases[-1]['count'])
    memory_ns = perf_counter_ns()-memory_start
    before_assembly_ns = perf_counter_ns()-began
    totals = {'moduli': len(cases), 'separate_roots': 2*len(cases),
              'verified_cases': sum(c['status'] == 'verified' for c in cases),
              'divisor_subtraction_updates': sum(c['base']['divisor_subtraction_updates'] for c in cases),
              'base_prefix_additions': sum(c['base']['prefix_additions'] for c in cases),
              'histogram_source_visits': sum(c['histogram_reference']['source_visits'] for c in cases),
              'histogram_correlation_products': sum(c['histogram_reference']['correlation_products'] for c in cases)}
    for key in ('calls', 'base_hits', 'cache_hits', 'memo_entries', 'group_visits',
                'weighted_k_terms', 'cache_index_divisions', 'index_fixed_point_checks'):
        totals['cold_'+key] = sum(c[root][key] for c in cases
                                 for root in ('cold_root_N', 'cold_root_N_minus_1'))
    result = {
        'title': 'Quotient-grouped scalar collision counts: fixed bounded experiment',
        'author': 'Dom the Developer', 'created_at_utc': created,
        'status': 'passed_with_declared_scope' if totals['verified_cases'] == len(cases)
                  else 'partial_reference_verification',
        'python': platform.python_version(), 'platform': platform.platform(),
        'moduli': list(MODULI), 'modulus_count': len(cases), 'maximum_input_bits': 24,
        'correctness_runs': 1,
        'constructor_inputs': 'N alone; fresh base and both root caches per modulus. No factors, primes, factorization, prior count, inverse-candidate enumeration, or supplied decomposition.',
        'recurrence': 'S(0)=0; S(n)=n*(n+1)//2-sum_{k=2..n}S(n//k), grouped at left l into quotient q=n//l and right endpoint r=n//q. Answer S(N)-S(N-1).',
        'threshold': 'B=min(N,1<<ceil(2*bit_length(N)/3)). The same B and prefix base serve two separate root caches.',
        'base_algorithm': 'Initialize phi[j]=j for j=0..B. In increasing d=1..B subtract finalized phi[d] from phi[2d],phi[3d],... . Prefix sums yield S through B. No prime detection, prime list, factor table, or factor output.',
        'cache_model': 'For each root n=N or N-1, a separate uint64 values array of length n//(B+1)+1. For a queried q>B store at index n//q; assert n//(n//q)==q. Zero is an unfilled sentinel because S(q)>0. No hash memoization. A second same-sized array stores diagnostic group counts only.',
        'validation': 'Independent N-only linear histogram and cyclic correlation for every completed reference. Largest reference is explicitly budgeted; incomplete reference cases cannot be marked verified. Warm results match cold results. Fixed-point quotient index assertions execute inside the measured recurrence.',
        'independence': '140 moduli. Two related summatory roots per modulus, one warm re-evaluation, historical comparisons, and the memory probe are not additional independent cases.',
        'cost_scope': 'First answer includes threshold selection, full divisor base construction, both root cache allocations, both fresh root queries and subtraction. First validated additionally includes the independent histogram and comparison. Root-online timing is conditional on paid base construction. Filled-cache timing is explicitly separate. Per-case wall includes diagnostics and warm query; it is not the first-answer total.',
        'amortization': 'For q evaluations of the same N and retained caches: (first_answer+(q-1)*one_observed_warm_query)/q. These are projections, not repeated performance measurements; new N receives fresh base and both caches. Reference verification is separately charged and excluded from these unvalidated projections.',
        'representation_scope': 'Base prefixes and caches use 64-bit unsigned arrays only because every fixed summatory value fits within 64 bits. This implementation is not an arbitrary-size integer algorithm. The 32-bit histogram is independently bounded to these small inputs.',
        'memory_scope': 'Logical payload bytes exclude Python object headers, recursion frames and metadata. Separate tracemalloc probe includes base construction and both fresh root queries, excludes histogram allocation, and reports Python allocations rather than RSS/native memory.',
        'logical_complexity_scope': 'The quotient grouping and direct-index cache are compatible with the supplied O(B log B + N/sqrt(B)) logical-operation proof. Small timings do not establish that bound, and logical operations do not make unbounded integer arithmetic constant-time. The N-based bound is still exponential in input bit length.',
        'novelty_and_limits': 'Classical summatory-totient recurrence applied to this scalar count. No novel factoring claim, factor extraction, cryptographic trial, or GNFS comparison. Obtaining the count on these bounded inputs is not a general factor-recovery workflow.',
        'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
        'operation_totals': totals,
        'timing_summary': {
            'scalar_first_answer_faster_than_histogram_cases': sum(
                c['status']=='verified' and c['time_ns']['T_first_answer'] < c['time_ns']['T_histogram_reference'] for c in cases),
            'scope': 'One fresh descriptive run. Histogram uses two linear passes; scalar includes fresh base and both caches. No repeated timing distribution.'},
        'prior_graph_comparisons': comparisons,
        'memory_probe': memory,
        'timings_ns': {'all_main_cases_including_reference_and_warm_query': main_ns,
                       'separate_memory_stage': memory_ns,
                       'all_work_before_result_assembly': before_assembly_ns},
        'timing_boundary': 'Nested stages are not additive totals. Overall boundary excludes result dictionary assembly, JSON encoding and file writing.',
        'source_sha256': {'scalar/scalar_experiment.py': sha(Path(__file__)),
                          'experiment/sparse-diagram-results.json': PRIOR_GRAPH_HASH},
        'cases': cases}
    output = HERE/'scalar-results.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'operation_totals': totals,
                      'timing_summary': result['timing_summary'], 'memory_probe': memory,
                      'timings_ns': result['timings_ns'], 'results_bytes': output.stat().st_size}, indent=2))


if __name__ == '__main__': main()
