"""Fixed small N-only sparse collision graphs. By Dom the Developer.

No arbitrary-target CLI, dense truth vector in the sparse constructor, factor
recovery, supplied factorization, or cryptographic-size input is supported.
The old dense constructor is used only for four declared small paired cases.
"""
from collections import Counter
from datetime import datetime, timezone
import gc
import hashlib
import importlib.util
import json
from pathlib import Path
import platform
from statistics import median
import sys
from time import get_clock_info, perf_counter_ns
import tracemalloc

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OVERLAP = tuple(range(1, 256, 2))
EXTENSION = (257, 289, 323, 899, 1763, 3599, 10403, 47053, 64507)
MODULI = OVERLAP + EXTENSION
PAIRED_MODULI = (15, 143, 253, 255)
ORDERS = ('x_then_y', 'y_then_x', 'interleaved_lsb', 'interleaved_msb',
          'interleaved_middle_out', 'interleaved_outside_in')
BASELINE_FILES = {
    'reference/dense/dense_diagram_experiment.py':
        'ed1e209f2e3bcd7700be33d021dae782be57bcfd21bd5519bf2fe1ef93c40d02',
    'reference/dense/dense-diagram-results.json':
        '2fbdea56c8726b94a5cbf269d6988c2c79e06dccf230d2933998264dcd913df8',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def variable_order(b, name):
    low = list(range(b)); high = list(reversed(low))
    if name == 'x_then_y':
        order = [('x', j) for j in high] + [('y', j) for j in high]
    elif name == 'y_then_x':
        order = [('y', j) for j in high] + [('x', j) for j in high]
    else:
        if name == 'interleaved_lsb': positions = low
        elif name == 'interleaved_msb': positions = high
        elif name == 'interleaved_middle_out':
            positions = sorted(low, key=lambda j: (abs(2*j-(b-1)), j))
        elif name == 'interleaved_outside_in':
            positions = []; left = 0; right = b-1
            while left <= right:
                positions.append(left)
                if left != right: positions.append(right)
                left += 1; right -= 1
        else: raise ValueError(name)
        order = [(axis, j) for j in positions for axis in ('x', 'y')]
    assert len(order) == 2*b and len(set(order)) == 2*b
    assert set(order) == {(axis, j) for axis in ('x', 'y') for j in range(b)}
    return order


def enumerate_pairs(n):
    """Enumerate the accepted pairs from N alone; no expected count is input."""
    if n not in MODULI: raise ValueError('Fixed bounded suite only')
    if n == 1:
        return [(0, 0)], {'candidate_visits': 1, 'inverse_attempts': 0,
                         'successful_inverses': 0, 'rejected_nonunits': 0,
                         'special_modulus_one_outputs': 1}
    half = (n+1)//2
    pairs = []; rejected = 0
    for u in range(n):
        try: v = pow(u, -1, n)
        except ValueError:
            rejected += 1
            continue
        x = ((u+v)*half) % n
        y = ((v-u)*half) % n
        pairs.append((x, y))
    return pairs, {'candidate_visits': n, 'inverse_attempts': n,
                   'successful_inverses': len(pairs),
                   'rejected_nonunits': rejected,
                   'special_modulus_one_outputs': 0}


def encode_words(pairs, order):
    words = []
    for x, y in pairs:
        word = 0
        for axis, j in order:
            word = (word << 1) | (((x if axis == 'x' else y) >> j) & 1)
        words.append(word)
    return words


def sparse_compile(words, depth):
    """Intern only prefixes of accepted words, with a shared zero residual.

    Local ID 0 denotes the zero function and is stored in a layer only when
    some prefix at that layer is absent. Positive IDs denote nonzero residuals.
    No loop or allocation ranges over the 2**depth complete input space.
    """
    current = {word: 1 for word in words}
    assert current
    terminals = {1: 1}
    if len(current) < (1 << depth): terminals[0] = 0
    prefix_counts = [0]*(depth+1); prefix_counts[depth] = len(current)
    layers = [None]*depth; child_visits = 0; pair_visits = 0
    for level in reversed(range(depth)):
        parent_prefixes = {prefix >> 1 for prefix in current}
        child_visits += len(current); pair_visits += len(parent_prefixes)
        nodes = {}; intern = {}; parents = {}
        if len(parent_prefixes) < (1 << level): nodes[0] = (0, 0)
        for prefix in parent_prefixes:
            pair = (current.get(prefix << 1, 0), current.get((prefix << 1) | 1, 0))
            assert pair != (0, 0)
            node = intern.get(pair)
            if node is None:
                node = len(intern)+1
                intern[pair] = node; nodes[node] = pair
            parents[prefix] = node
        prefix_counts[level] = len(parents)
        layers[level] = nodes; current = parents
    assert set(current) == {0}
    return {'layers': layers, 'terminals': terminals, 'root': current[0],
            'prefix_counts': prefix_counts,
            'prefix_child_visits': child_visits,
            'prefix_pair_visits': pair_visits,
            'accepted_word_map_insertions': len(words)}


def count_graph(graph):
    counts = graph['terminals'].copy(); additions = 0
    for layer in reversed(graph['layers']):
        counts = {node: counts[a]+counts[b] for node, (a, b) in layer.items()}
        additions += len(layer)
    return counts[graph['root']], additions


def reconstruct_accepted(graph):
    """Traverse accepted prefixes, pruning the certified all-zero residual."""
    for layer in graph['layers']:
        if 0 in layer: assert layer[0] == (0, 0)
    if 0 in graph['terminals']: assert graph['terminals'][0] == 0
    depth = len(graph['layers']); stack = [(0, graph['root'], 0)]
    words = set(); visits = 0; pruned_edges = 0
    while stack:
        level, node, prefix = stack.pop(); visits += 1
        assert node != 0
        if level == depth:
            assert graph['terminals'][node] == 1
            assert prefix not in words
            words.add(prefix)
            continue
        a, b = graph['layers'][level][node]
        if a: stack.append((level+1, a, prefix << 1))
        else: pruned_edges += 1
        if b: stack.append((level+1, b, (prefix << 1) | 1))
        else: pruned_edges += 1
    return words, visits, pruned_edges


def verify_order(graph, words, pairs, order):
    encoded = set(words)
    assert len(encoded) == len(words)
    reconstructed, visits, pruned = reconstruct_accepted(graph)
    assert reconstructed == encoded
    decoded = set(); depth = len(order)
    for word in reconstructed:
        x = 0; y = 0
        for i, (axis, j) in enumerate(order):
            bit = (word >> (depth-1-i)) & 1
            if axis == 'x': x |= bit << j
            else: y |= bit << j
        decoded.add((x, y))
    assert decoded == set(pairs)
    return {'accepted_paths_reconstructed': len(reconstructed),
            'reconstruction_prefix_visits': visits,
            'pruned_zero_edges': pruned,
            'decoded_bit_positions': len(words)*depth,
            'accepted_words_unique': True,
            'all_accepted_paths_match': True,
            'decode_matches_enumerated_pairs': True}


def verify_pairs(n, pairs):
    assert len(set(pairs)) == len(pairs)
    for x, y in pairs:
        assert 0 <= x < n and 0 <= y < n
        assert (x*x-y*y-1) % n == 0
        if n > 1:
            u = (x-y) % n; v = (x+y) % n
            assert u*v % n == 1
    return len(pairs)


def reference_count(n):
    histogram = [0]*n
    for x in range(n): histogram[x*x % n] += 1
    return sum(histogram[t]*histogram[(t-1) % n] for t in range(n))


def graph_summary(graph):
    widths = [len(layer) for layer in graph['layers']] + [len(graph['terminals'])]
    zeros = [0 in layer for layer in graph['layers']] + [0 in graph['terminals']]
    nonterminal = sum(widths[:-1]); terminals = widths[-1]
    prefixes = graph['prefix_counts']
    assert all(zero == (prefixes[i] < (1 << i)) for i, zero in enumerate(zeros))
    return {'layer_widths': widths, 'reachable_zero_residual_by_layer': zeros,
            'nonzero_prefix_counts': prefixes, 'peak_layer_width': max(widths),
            'reachable_layer_states': sum(widths), 'nonterminal_states': nonterminal,
            'terminal_states': terminals,
            'transition_edges_with_multiplicity': 2*nonterminal,
            'equal_child_nodes': sum(a == b for layer in graph['layers']
                                     for a, b in layer.values()),
            'prefix_child_visits': graph['prefix_child_visits'],
            'prefix_pair_visits': graph['prefix_pair_visits'],
            'child_dictionary_lookups': 2*graph['prefix_pair_visits'],
            'intern_dictionary_lookups': graph['prefix_pair_visits'],
            'accepted_word_map_insertions': graph['accepted_word_map_insertions'],
            'prefix_map_entries_all_layers': sum(prefixes),
            'peak_nonzero_prefix_map_entries': max(prefixes),
            'logical_index_integer_fields': sum(widths)+2*nonterminal+terminals+1}


def charge_costs(row, setup, enumeration, pair_check, reference, comparison):
    tm = row['time_ns']
    tm['T_setup_charged'] = setup
    tm['T_inverse_candidate_scan_charged'] = enumeration
    tm['T_pair_validation_charged'] = pair_check
    tm['T_histogram_reference_charged'] = reference
    tm['T_count_comparison_all_orders_charged'] = comparison
    construction = setup+enumeration+tm['T_word_reordering']+tm['T_sparse_compile']
    validation = pair_check+tm['T_accepted_path_verification']+reference+comparison
    tm['T_total_construction'] = construction
    tm['T_verification_charged'] = validation
    tm['T_first_answer'] = construction+tm['T_online_count']
    tm['T_first_validated_answer'] = tm['T_first_answer']+validation
    tm['amortized_same_graph_projection'] = {
        str(q): {'average_answer_ns': construction/q+tm['T_online_count'],
                 'average_validated_ns_if_full_validation_each_time':
                     construction/q+tm['T_online_count']+validation}
        for q in (1, 10, 100)}


def dense_paired_run(module, n, orders, sparse_rows, setup, reference, reference_ns):
    assert n in PAIRED_MODULI
    began = perf_counter_ns()
    start = perf_counter_ns(); b, side, truth = module.build_truth(n)
    truth_ns = perf_counter_ns()-start; rows = []
    for name in ORDERS:
        start = perf_counter_ns(); ordered = module.reorder(side, truth, orders[name])
        reorder_ns = perf_counter_ns()-start
        start = perf_counter_ns(); graph = module.compile_layered(ordered, 2*b)
        compile_ns = perf_counter_ns()-start
        start = perf_counter_ns(); count, additions = module.count_graph(graph)
        online_ns = perf_counter_ns()-start
        start = perf_counter_ns(); expanded, _ = module.expand_graph(graph)
        assert expanded == ordered and count == reference
        verification_ns = perf_counter_ns()-start
        sparse = next(row for row in sparse_rows if row['order'] == name)
        summary = module.graph_summary(graph)
        assert summary['layer_widths'] == sparse['layer_widths']
        assert summary['reachable_layer_states'] == sparse['reachable_layer_states']
        first = setup+truth_ns+reorder_ns+compile_ns+online_ns
        rows.append({'order': name, 'count': count, **summary,
                     'count_additions': additions,
                     'dense_truth_positions': side*side,
                     'dense_pair_predicates': n*n,
                     'dense_compile_pair_visits': graph['merge_pair_visits'],
                     'time_ns': {'T_setup_charged': setup,
                                 'T_dense_truth_construction': truth_ns,
                                 'T_dense_order_rearrangement': reorder_ns,
                                 'T_dense_graph_compile': compile_ns,
                                 'T_online_count': online_ns,
                                 'T_full_truth_verification_and_scalar_check': verification_ns,
                                 'T_histogram_reference_charged': reference_ns,
                                 'T_first_answer': first,
                                 'T_first_validated_answer': first+verification_ns+reference_ns},
                     'sparse_first_answer_ns': sparse['time_ns']['T_first_answer'],
                     'dense_to_sparse_first_answer_ratio': first/sparse['time_ns']['T_first_answer'],
                     'sparse_faster_first_answer_observed': sparse['time_ns']['T_first_answer'] < first})
    return {'N': n, 'rows': rows, 'physical_wall_ns': perf_counter_ns()-began,
            'protocol': 'One retained paired block: six sparse orders followed by six dense orders for this modulus. Shared setup is conservatively charged to each first answer; each construction includes its own measured candidate/truth stage. No randomized run order or repeated performance sample.'}


def memory_probe(n, name, reference):
    gc.collect(); tracemalloc.start(); began = perf_counter_ns()
    b = (n-1).bit_length(); order = variable_order(b, name)
    pairs, _ = enumerate_pairs(n); words = encode_words(pairs, order)
    graph = sparse_compile(words, 2*b); count, _ = count_graph(graph)
    verify_pairs(n, pairs); verification = verify_order(graph, words, pairs, order)
    assert count == reference
    current, peak = tracemalloc.get_traced_memory()
    elapsed = perf_counter_ns()-began; tracemalloc.stop()
    return {'N': n, 'order': name, 'elapsed_with_tracing_ns': elapsed,
            'current_traced_python_bytes': current, 'peak_traced_python_bytes': peak,
            'logical_index': graph_summary(graph), 'verification': verification,
            'dense_truth_positions_not_allocated': 1 << (2*b),
            'scope': 'Fresh order setup, inverse candidate scan, accepted-word encoding, sparse graph compilation, counting, pair validation and accepted-path reconstruction/decoding. Candidate pairs, encoded words and graph remain alive at the reading; verification temporary sets have returned. Batch metadata and the independently computed scalar reference exist outside tracing. Python traced allocations, not RSS/native totals; this reuses an existing case.'}


def summarize(cases):
    out = {}
    for name in ORDERS:
        rows = [next(row for row in case['orders'] if row['order'] == name) for case in cases]
        states = [row['reachable_layer_states'] for row in rows]
        out[name] = {'sum_states': sum(states), 'median_states': median(states),
                     'max_states': max(states),
                     'max_state_moduli': [case['N'] for case, row in zip(cases, rows)
                                          if row['reachable_layer_states'] == max(states)],
                     'tied_minimum_state_count_cases': sum(
                         row['reachable_layer_states'] == min(r['reachable_layer_states'] for r in case['orders'])
                         for row, case in zip(rows, cases)),
                     'sum_prefix_pair_visits': sum(row['prefix_pair_visits'] for row in rows),
                     'sum_first_answer_ns': sum(row['time_ns']['T_first_answer'] for row in rows),
                     'sum_first_validated_answer_ns': sum(row['time_ns']['T_first_validated_answer'] for row in rows)}
    return out


def main():
    if len(sys.argv) != 1: raise SystemExit('Fixed small suite only; no arguments accepted.')
    created = datetime.now(timezone.utc).isoformat(); suite_start = perf_counter_ns()
    for name, expected in BASELINE_FILES.items(): assert digest(ROOT/name) == expected
    spec = importlib.util.spec_from_file_location('bounded_dense_baseline', ROOT/'reference/dense/dense_diagram_experiment.py')
    dense = importlib.util.module_from_spec(spec); spec.loader.exec_module(dense)
    cases = []; paired = []; totals = Counter()
    for n in MODULI:
        case_start = perf_counter_ns(); start = perf_counter_ns()
        b = (n-1).bit_length(); orders = {name: variable_order(b, name) for name in ORDERS}
        setup_ns = perf_counter_ns()-start
        start = perf_counter_ns(); pairs, inverse_work = enumerate_pairs(n)
        enumeration_ns = perf_counter_ns()-start; rows = []
        for name in ORDERS:
            stage_start = perf_counter_ns()
            start = perf_counter_ns(); words = encode_words(pairs, orders[name])
            reorder_ns = perf_counter_ns()-start
            start = perf_counter_ns(); graph = sparse_compile(words, 2*b)
            compile_ns = perf_counter_ns()-start
            start = perf_counter_ns(); count, additions = count_graph(graph)
            online_ns = perf_counter_ns()-start
            start = perf_counter_ns(); verification = verify_order(graph, words, pairs, orders[name])
            verify_ns = perf_counter_ns()-start
            summary = graph_summary(graph)
            assert verification['reconstruction_prefix_visits'] == summary['prefix_map_entries_all_layers']
            rows.append({'order': name, 'variables': orders[name], 'count': count,
                         **summary, 'count_additions': additions,
                         'word_encoding_bit_visits': len(pairs)*2*b,
                         'verification': verification,
                         'time_ns': {'T_word_reordering': reorder_ns,
                                     'T_sparse_compile': compile_ns,
                                     'T_online_count': online_ns,
                                     'T_accepted_path_verification': verify_ns,
                                     'T_order_stage_wall': perf_counter_ns()-stage_start}})
        start = perf_counter_ns(); pair_checks = verify_pairs(n, pairs)
        pair_check_ns = perf_counter_ns()-start
        start = perf_counter_ns(); reference = reference_count(n)
        reference_ns = perf_counter_ns()-start
        start = perf_counter_ns()
        assert len(pairs) == reference
        for row in rows: assert row['count'] == reference
        comparison_ns = perf_counter_ns()-start
        for row in rows: charge_costs(row, setup_ns, enumeration_ns, pair_check_ns, reference_ns, comparison_ns)
        wall = perf_counter_ns()-case_start
        case = {'N': n, 'bits_per_variable': b, 'accepted_pairs': len(pairs),
                'padded_truth_positions_not_allocated': 1 << (2*b),
                'candidate_inverse_work': inverse_work,
                'pair_predicates_verified': pair_checks,
                'reference_count': reference, 'histogram_source_visits': n,
                'histogram_products': n, 'setup_ns': setup_ns,
                'inverse_candidate_scan_ns': enumeration_ns,
                'pair_validation_ns': pair_check_ns,
                'histogram_reference_ns': reference_ns,
                'count_comparison_all_orders_ns': comparison_ns,
                'sparse_case_wall_ns': wall,
                'physical_sparse_batch_average_per_order_ns': wall/len(ORDERS),
                'orders': rows}
        cases.append(case)
        totals.update(inverse_work)
        totals['accepted_pairs_enumerated'] += len(pairs)
        totals['pair_predicates_verified'] += pair_checks
        totals['histogram_source_visits'] += n; totals['histogram_products'] += n
        totals['order_count_comparisons'] += len(ORDERS)
        for row in rows:
            for key in ('prefix_child_visits', 'prefix_pair_visits', 'child_dictionary_lookups',
                        'intern_dictionary_lookups', 'accepted_word_map_insertions',
                        'prefix_map_entries_all_layers', 'word_encoding_bit_visits', 'count_additions'):
                totals[key] += row[key]
            totals['accepted_paths_reconstructed'] += row['verification']['accepted_paths_reconstructed']
        if n in PAIRED_MODULI:
            paired.append(dense_paired_run(dense, n, orders, rows, setup_ns, reference, reference_ns))
        if n in EXTENSION:
            print(json.dumps({'progress_N': n, 'accepted_pairs': len(pairs),
                              'state_counts': [row['reachable_layer_states'] for row in rows]}), flush=True)
    main_ns = perf_counter_ns()-suite_start

    # Historical answers are loaded only after every fresh constructor has finished.
    start = perf_counter_ns()
    baseline = json.loads((ROOT/'reference/dense/dense-diagram-results.json').read_text())
    historical = {case['N']: case for case in baseline['cases']}
    historical_checks = 0
    fields = ('layer_widths', 'reachable_layer_states', 'nonterminal_states',
              'terminal_states', 'transition_edges_with_multiplicity',
              'equal_child_nodes', 'peak_layer_width', 'count')
    for case in cases[:len(OVERLAP)]:
        old_rows = {row['order']: row for row in historical[case['N']]['orders']}
        for row in case['orders']:
            old = old_rows[row['order']]
            for field in fields: assert row[field] == old[field], (case['N'], row['order'], field)
            historical_checks += 1
    assert historical_checks == 768
    overlap_ns = perf_counter_ns()-start
    largest = cases[-1]
    chosen = max(largest['orders'], key=lambda row: row['reachable_layer_states'])['order']
    memory_start = perf_counter_ns()
    memory = memory_probe(largest['N'], chosen, largest['reference_count'])
    memory_ns = perf_counter_ns()-memory_start
    before_assembly = perf_counter_ns()-suite_start
    for name, expected in BASELINE_FILES.items(): assert digest(ROOT/name) == expected
    result = {
        'title': 'Sparse N-only collision graphs: fixed bounded experiment',
        'author': 'Dom the Developer', 'status': 'passed_with_declared_scope',
        'created_at_utc': created, 'python': platform.python_version(),
        'platform': platform.platform(), 'clock': vars(get_clock_info('perf_counter')),
        'correctness_runs': 1, 'moduli': list(MODULI), 'modulus_count': len(MODULI),
        'overlap_modulus_count': len(OVERLAP), 'extension_moduli': list(EXTENSION),
        'order_instances': len(MODULI)*len(ORDERS), 'orders': list(ORDERS),
        'maximum_bits_per_variable': max((n-1).bit_length() for n in MODULI),
        'constructor_inputs': 'N and declared order only; no factors, prior count, totient, or supplied decomposition. Historical results are loaded after all fresh constructors finish.',
        'predicate': 'x<N and y<N and x*x-y*y == 1 mod N, with b=(N-1).bit_length(), x,y<2**b.',
        'enumeration': 'N=1 gives (0,0). Otherwise scan u=0..N-1, use pow(u,-1,N) only when inverse exists, set v to the inverse, x=(u+v)*((N+1)//2) mod N and y=(v-u)*((N+1)//2) mod N.',
        'sparse_representation': 'Only accepted words and their nonzero prefixes are materialized. Missing prefixes use shared zero residual ID 0, stored at a layer only if at least one prefix is missing. Intern ordered child pairs separately in every layer; retain equal-child multiplicity. Canonical layered diagram, not fully reduced OBDD.',
        'dense_truth_allocations_in_sparse_constructor': 0,
        'dense_execution_scope': 'Fresh dense truth construction only at N=15,143,253,255 for 24 within-run paired order comparisons. No extension case allocates its dense truth space.',
        'validation': 'Every accepted pair satisfies predicate and is unique; every accepted graph path is reconstructed and compared as a set to encoded words, then decoded back to pairs. Independent N-only histogram agrees. All 768 overlap graphs match every historical layer width, count, total, edges, terminals, equal-child nodes, and peak width.',
        'independence': '137 moduli and 822 order instances, not 822 independent mathematical inputs. Six orders share each predicate. Historical checks, 24 fresh dense pairs, and memory probe reuse cases.',
        'cost_scope': 'Candidate inverse scan and word reordering are charged to each first answer, as are graph compilation and online evaluation. Common stages may be physically shared within one modulus only. Validation includes pair checks, graph reconstruction/decode, histogram and scalar comparison. Historical-record audit is separate. Timing values are one descriptive retained run, not statistical speed claims.',
        'amortization': 'Projections at q=1,10,100 are arithmetic projections from the single observed online time for repeated evaluations of the SAME compiled N/predicate/order. Construction is paid once. Validated projections explicitly repeat full measured verification each time. No construction sharing across new moduli. Physical case_wall/6 is a batch average, not this amortization.',
        'logical_index_scope': 'logical_index_integer_fields counts stored node IDs, two child IDs per nonterminal, terminal values, and root ID. It excludes layer-width/order/prefix metadata, container overhead, integer object sizes and verification sets. Allocation probe supplies a separate measured Python peak.',
        'limitations': 'Inverse candidate enumeration is still N candidates, exponential in log N, and extended-Euclidean inverse work is not constant-time in bit length. Sparse prefix work is separately recorded. Avoiding dense truth storage is distinct from being faster in wall time. No faster-than-histogram scalar counting claim, factor recovery, cryptographic trial, or global variable-order optimality claim.',
        'factor_recovery_trials': 0, 'cryptographic_size_evaluations': 0,
        'operation_totals': dict(totals),
        'historical_overlap_audit': {'order_instances_checked': historical_checks,
                                    'fields_checked_per_instance': list(fields),
                                    'all_matched': True, 'time_ns': overlap_ns},
        'paired_dense_comparison': paired,
        'paired_summary': {'order_pairs': sum(len(p['rows']) for p in paired),
                           'sparse_faster_first_answer_pairs': sum(r['sparse_faster_first_answer_observed'] for p in paired for r in p['rows']),
                           'note': 'Always sparse block before dense block. One paired pass; timings include Python implementation choices and process state. No asymptotic inference.'},
        'overlap_order_summaries': summarize(cases[:len(OVERLAP)]),
        'extension_order_summaries': summarize(cases[len(OVERLAP):]),
        'memory_probe_selection': 'Greatest retained-state order at the largest declared N=64507; not maximum peak memory over every case/order.',
        'memory_probe': memory,
        'timings_ns': {'main_sparse_cases_and_small_paired_dense_blocks': main_ns,
                       'historical_overlap_audit': overlap_ns,
                       'separate_memory_stage': memory_ns,
                       'all_work_before_result_assembly': before_assembly},
        'timing_boundary': 'Nested stages, not additive totals. Overall boundary excludes result dictionary assembly, JSON encoding and file writing. Shared hypothetical construction charges are not physical run time.',
        'source_sha256': {'experiment/sparse_diagram_experiment.py': digest(Path(__file__)), **BASELINE_FILES},
        'cases': cases,
    }
    output = HERE/'sparse-diagram-results.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'moduli': len(MODULI),
                      'order_instances': result['order_instances'],
                      'operation_totals': dict(totals),
                      'paired_summary': result['paired_summary'],
                      'memory_peak_bytes': memory['peak_traced_python_bytes'],
                      'timings_ns': result['timings_ns'], 'results_bytes': output.stat().st_size}, indent=2))


if __name__ == '__main__': main()
