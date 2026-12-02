#!/usr/bin/env python3
"""Fixed forward structural census. Public byline: Dom the Developer.

The inputs are known small prime pairs. Graphs and G polynomials use their
known words and labels. This is not an arbitrary-N or blind recovery tool.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import platform
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
RESULT_DIR = ROOT.parents[3] / 'artifacts' / 'algebraic-sequences' / 'round16' / 'experiment'
PRIME_GROUPS = ((3, (5, 7)), (4, (11, 13)),
                (5, (17, 19, 23, 29, 31)),
                (6, (37, 41, 43, 47, 53, 59, 61)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trim(polynomial):
    result = list(polynomial)
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def poly_add(left, right):
    out = [0] * max(len(left), len(right))
    for i, value in enumerate(left):
        out[i] += value
    for i, value in enumerate(right):
        out[i] += value
    return trim(out)


def poly_sub(left, right):
    return poly_add(left, [-value for value in right])


def monomial(exponent):
    require(0 <= exponent <= 62, 'Fixed exponent cap exceeded.')
    return [0] * exponent + [1]


def times_one_minus_z(polynomial):
    return poly_sub(polynomial, [0] + list(polynomial))


def build_live(words):
    require(len(words) == 2 and len(set(words)) == 2, 'Need two known words.')
    m = len(words[0])
    require(6 <= m <= 12 and len(words[1]) == m, 'Fixed word cap exceeded.')
    prefix_ids, layers = [], []
    for j in range(m + 1):
        prefixes = sorted({word[:j] for word in words})
        languages = {prefix: tuple(sorted(word[j:] for word in words
                                          if word.startswith(prefix)))
                     for prefix in prefixes}
        distinct = sorted(set(languages.values()))
        indices = {language: i for i, language in enumerate(distinct)}
        prefix_ids.append({prefix: indices[language] for prefix, language in languages.items()})
        layers.append([{'id': i, 'continuation_words': list(language),
                        'accepting': j == m, 'edges': []}
                       for i, language in enumerate(distinct)])
    for j in range(m):
        signatures = {}
        for prefix, class_id in prefix_ids[j].items():
            edges = tuple((bit, prefix_ids[j + 1][prefix + str(bit)])
                          for bit in (0, 1) if prefix + str(bit) in prefix_ids[j + 1])
            if class_id in signatures:
                require(signatures[class_id] == edges, 'Merge has inconsistent edges.')
            else:
                signatures[class_id] = edges
        for class_id, edges in signatures.items():
            layers[j][class_id]['edges'] = [{'bit': bit, 'to': target} for bit, target in edges]
    return {'word_length': m, 'root_id': prefix_ids[0][''],
            'missing_transition': 'reject', 'layers': layers}, sum(map(len, prefix_ids))


def trace_word(graph, word):
    require(len(word) == graph['word_length'] <= 12, 'Wrong fixed word length.')
    state, path = graph['root_id'], []
    for layer, character in enumerate(word):
        bit = int(character)
        matches = [edge['to'] for edge in graph['layers'][layer][state]['edges']
                   if edge['bit'] == bit]
        if not matches:
            return False, path
        require(len(matches) == 1, 'Graph is not deterministic.')
        target = matches[0]
        path.append((layer, state, bit, target))
        state = target
    return graph['layers'][-1][state]['accepting'], path


def edge_set(graph):
    return {(layer, node['id'], edge['bit'], edge['to'])
            for layer, nodes in enumerate(graph['layers'][:-1])
            for node in nodes for edge in node['edges']}


def transport(source, target):
    require(source['b'] == target['b'], 'Transport requires equal operand widths.')
    b, m = source['b'], source['m']
    sw, tw = source['words'], target['words']
    edits = []
    for left, right in zip(sw, tw):
        mask = int(left, 2) ^ int(right, 2)
        require((int(left, 2) ^ mask) == int(right, 2), 'Known word edit failed.')
        edits.append({'source_word': left, 'target_word': right,
                      'xor_mask': format(mask, f'0{m}b'),
                      'changed_positions': [i + 1 for i, (x, y) in enumerate(zip(left, right)) if x != y]})
    hp, hq = source['p'] ^ target['p'], source['q'] ^ target['q']
    require(int(edits[0]['xor_mask'], 2) == ((hp << b) | hq), 'First half-mask identity failed.')
    require(int(edits[1]['xor_mask'], 2) == ((hq << b) | hp), 'Swapped half-mask identity failed.')
    source_values, target_values = {int(w, 2) for w in sw}, {int(w, 2) for w in tw}
    # Completeness: the first source word must map to one of the two target words.
    candidates = {int(sw[0], 2) ^ value for value in target_values}
    masks = sorted(mask for mask in candidates
                   if {value ^ mask for value in source_values} == target_values)
    equal_xor = source['operand_xor'] == target['operand_xor']
    require(bool(masks) == equal_xor and len(masks) in (0, 2), 'Common XOR criterion failed.')
    for mask in masks:
        require((mask >> b) == (mask & ((1 << b) - 1)), 'Common mask halves differ.')
    same_topology = source['topology_key'] == target['topology_key']
    require(same_topology == (source['live_widths'] == target['live_widths']),
            'Topology key differs from its layer-width signature.')
    if equal_xor:
        require(same_topology, 'A common XOR relabeling changed the topology.')
    graph_map = None
    if same_topology:
        vertex_maps, edges = [dict() for _ in range(m + 1)], {}
        for left, right in zip(sw, tw):
            left_ok, left_path = trace_word(source['graph'], left)
            right_ok, right_path = trace_word(target['graph'], right)
            require(left_ok and right_ok, 'Known transport path rejected.')
            for left_edge, right_edge in zip(left_path, right_path):
                layer, left_id, _, left_to = left_edge
                _, right_id, _, right_to = right_edge
                for j, before, after in ((layer, left_id, right_id), (layer + 1, left_to, right_to)):
                    if before in vertex_maps[j]:
                        require(vertex_maps[j][before] == after, 'Shared vertex map inconsistent.')
                    else:
                        vertex_maps[j][before] = after
                if left_edge in edges:
                    require(edges[left_edge] == right_edge, 'Shared edge map inconsistent.')
                else:
                    edges[left_edge] = right_edge
        require(set(edges) == edge_set(source['graph']), 'Source edge mapping incomplete.')
        require(set(edges.values()) == edge_set(target['graph']), 'Target edge mapping incomplete.')
        require(len(edges) == len(set(edges.values())), 'Edge mapping not injective.')
        for j, mapping in enumerate(vertex_maps):
            require(len(mapping) == len(set(mapping.values())) == source['live_widths'][j]
                    == target['live_widths'][j], 'Vertex mapping not bijective.')
        graph_map = {'vertex_bijections_by_layer': [{str(k): v for k, v in sorted(mp.items())}
                                                   for mp in vertex_maps],
                     'edge_bijection': [{'source': list(a), 'target': list(z)}
                                       for a, z in sorted(edges.items())],
                     'edge_label_changes': sum(a[2] != z[2] for a, z in edges.items()),
                     'alignment': 'Canonical p||q path maps to canonical p_next||q_next path.'}
    canonical_mask = ((hp << b) | hq)
    require((canonical_mask in masks) == equal_xor, 'Canonical common-mask criterion failed.')
    return {'source_N': source['N'], 'target_N': target['N'],
            'same_product_bit_length': source['N'].bit_length() == target['N'].bit_length(),
            'same_unlabelled_topology': same_topology,
            'same_labelled_language': set(sw) == set(tw),
            'operand_edit_masks': {'p_xor_p_next': hp, 'q_xor_q_next': hq},
            'per_path_edits': edits, 'same_operand_xor_difference': equal_xor,
            'common_layerwise_xor_masks_as_unordered_language': [format(mask, f'0{m}b') for mask in masks],
            'canonical_common_mask': format(canonical_mask, f'0{m}b') if equal_xor else None,
            'complete_mask_candidates_tested': len(candidates),
            'unlabelled_graph_isomorphism_with_edge_relabelling': graph_map}


def g_difference(source, target):
    q, q_next = source['q'], target['q']
    difference = poly_sub(target['G_coefficients'], source['G_coefficients'])
    left = times_one_minus_z(difference)
    right = poly_sub(monomial(q - 1), monomial(q_next - 1))
    require(left == right and sum(difference) == q_next - q, 'G difference identity failed.')
    nonzero = [i for i, coefficient in enumerate(difference) if coefficient]
    require(nonzero == list(range(min(q, q_next) - 1, max(q, q_next) - 1)),
            'G difference is not the stated contiguous block.')
    sign = (q_next > q) - (q_next < q)
    require(all(difference[i] == sign for i in nonzero), 'G block signs differ.')
    return {'q': q, 'q_next': q_next, 'delta_q': q_next - q,
            'difference_coefficients_ascending': difference,
            'times_1_minus_z_coefficients': left, 'monomial_difference_coefficients': right,
            'signed_block': {'sign': sign, 'length': abs(q_next - q),
                             'first_exponent': nonzero[0] if nonzero else None,
                             'last_exponent': nonzero[-1] if nonzero else None},
            'evaluation_at_1': sum(difference), 'exact_identity_passed': True}


def main():
    RESULT_DIR.mkdir(parents=True, exist_ok=True)
    require(len(sys.argv) == 1, 'This fixed census accepts no arguments.')
    require(tuple(b for b, _ in PRIME_GROUPS) == (3, 4, 5, 6)
            and tuple(len(primes) for _, primes in PRIME_GROUPS) == (2, 2, 5, 7),
            'Fixed prime domain changed.')
    started = perf_counter()
    cases, by_width = [], defaultdict(list)
    for b, primes in PRIME_GROUPS:
        require(tuple(sorted(set(primes))) == primes, 'Prime domain is not ordered/distinct.')
        for prime in primes:
            require(prime <= 63 and prime.bit_length() == b
                    and all(prime % divisor for divisor in range(2, isqrt(prime) + 1)),
                    'Expected a fixed prime of the stated width, at most 63.')
        for q, p in combinations(primes, 2):
            n, m = p * q, 2 * b
            pb, qb = format(p, f'0{b}b'), format(q, f'0{b}b')
            words = [pb + qb, qb + pb]
            differences = [i + 1 for i, (x, y) in enumerate(zip(*words)) if x != y]
            a, d = differences[0], differences[-1]
            operand_differences = [i + 1 for i, (x, y) in enumerate(zip(pb, qb)) if x != y]
            require(a == operand_differences[0] and d == b + operand_differences[-1],
                    'Word and operand difference positions disagree.')
            graph, raw_prefix_nodes = build_live(words)
            widths = [len(layer) for layer in graph['layers']]
            vertices, graph_edges = sum(widths), len(edge_set(graph))
            require([j for j, width in enumerate(widths) if width == 2] == list(range(a, d)),
                    'Two-wide region differs from [a,d).')
            require(all(width in (1, 2) for width in widths), 'Unexpected live graph width.')
            require(vertices == m + 1 + d - a and graph_edges == vertices,
                    'Exact live graph counts failed.')
            require(raw_prefix_nodes == 2 * m - a + 2, 'Known-word trie count differs.')
            accepted_count = successful_steps = transition_tests = 0
            for value in range(1 << m):
                candidate = format(value, f'0{m}b')
                accepts, path = trace_word(graph, candidate)
                require(accepts == (candidate in words), 'Forward graph changed the known language.')
                accepted_count += accepts
                successful_steps += len(path)
                transition_tests += len(path) + (not accepts)
            require(accepted_count == 2, 'Expected exactly two accepted edge-label words.')
            traces = []
            for role, word in zip(('p||q', 'q||p'), words):
                accepts, path = trace_word(graph, word)
                require(accepts, 'Known word rejected.')
                traces.append({'role': role, 'word': word, 'edges': [list(edge) for edge in path]})
            g = [1] * (q - 1)
            require(times_one_minus_z(g) == poly_sub([1], monomial(q - 1))
                    and sum(g) == q - 1, 'G identity failed for known q.')
            case = {'id': f'b{b}_p{p}_q{q}', 'b': b, 'm': m, 'p': p, 'q': q, 'N': n,
                    'product_bits': n.bit_length(), 'p_bits': pb, 'q_bits': qb,
                    'words': words, 'route_order': ['p||q', 'q||p'],
                    'first_differing_position_a': a, 'last_differing_position_d': d,
                    'operand_differing_positions': operand_differences,
                    'word_differing_positions': differences,
                    'operand_xor': p ^ q, 'operand_xor_bits': format(p ^ q, f'0{b}b'),
                    'topology_key': [m, a, d], 'live_widths': widths,
                    'live_vertices': vertices, 'live_edges': graph_edges,
                    'raw_known_word_prefix_vertices': raw_prefix_nodes,
                    'graph': graph, 'accepted_path_traces': traces,
                    'G_coefficients': g, 'G_degree': q - 2, 'G_value_at_1': q - 1,
                    'validation': {'candidate_words_checked': 1 << m,
                                   'accepted_words': accepted_count,
                                   'successful_edge_steps': successful_steps,
                                   'bit_transition_tests': transition_tests,
                                   'all_words_match_supplied_language': True}}
            cases.append(case)
            by_width[b].append(case)
    require(len(cases) == 33 and len({case['N'] for case in cases}) == 33,
            'Expected 33 distinct forward-generated products.')
    cases.sort(key=lambda case: case['N'])
    for group in by_width.values():
        group.sort(key=lambda case: case['N'])
    topology_groups = defaultdict(list)
    for case in cases:
        topology_groups[tuple(case['topology_key'])].append(case)
    labelled_languages = {(case['m'], tuple(sorted(case['words']))) for case in cases}
    require(len(labelled_languages) == 33, 'Different prime pairs share the labelled language.')
    comparisons, comparison_indices = [], {}
    for b in sorted(by_width):
        for source, target in combinations(by_width[b], 2):
            comparison = transport(source, target)
            comparison['G_difference'] = g_difference(source, target)
            require(not comparison['same_labelled_language'], 'Distinct cases have equal labels.')
            comparison_indices[(source['N'], target['N'])] = len(comparisons)
            comparisons.append(comparison)
    require(len(comparisons) == 255, 'Expected 255 same-width graph comparisons.')

    transitions, telescoping = [], [0]
    for source, target in zip(cases, cases[1:]):
        dp, dq, dn = target['p'] - source['p'], target['q'] - source['q'], target['N'] - source['N']
        require(dn == source['q'] * dp + source['p'] * dq + dp * dq,
                'Known product difference identity failed.')
        difference = g_difference(source, target)
        telescoping = poly_add(telescoping, difference['difference_coefficients_ascending'])
        same_width = source['b'] == target['b']
        transitions.append({'source_N': source['N'], 'target_N': target['N'],
                            'source_p': source['p'], 'source_q': source['q'],
                            'target_p': target['p'], 'target_q': target['q'],
                            'delta_N': dn, 'delta_p': dp, 'delta_q': dq,
                            'source_topology_key': source['topology_key'],
                            'target_topology_key': target['topology_key'],
                            'same_operand_width': same_width,
                            'word_transport_comparison_index': comparison_indices[(source['N'], target['N'])] if same_width else None,
                            'width_change_note': None if same_width else 'Word lengths differ; no silent fixed-length word transport is claimed.',
                            'G_difference': difference,
                            'known_product_difference_identity_passed': True})
    require(len(transitions) == 32 and sum(t['same_operand_width'] for t in transitions) == 29,
            'Unexpected consecutive-transition count.')
    require(telescoping == poly_sub(cases[-1]['G_coefficients'], cases[0]['G_coefficients']),
            'Consecutive G differences failed to telescope.')
    same_topology = [c for c in comparisons if c['same_unlabelled_topology']]
    equal_xor = [c for c in comparisons if c['same_operand_xor_difference']]
    collision = comparisons[comparison_indices[(551, 667)]]
    require(collision['same_unlabelled_topology'] and collision['same_product_bit_length']
            and not collision['common_layerwise_xor_masks_as_unordered_language'],
            'The fixed 551/667 collision failed.')
    positive = comparisons[comparison_indices[(527, 551)]]
    require(positive['canonical_common_mask'] == '0001000010', 'Fixed common-mask example failed.')
    delta_signs = Counter('positive' if t['delta_q'] > 0 else 'negative' if t['delta_q'] < 0 else 'zero'
                         for t in transitions)
    grouped = []
    for key, members in sorted(topology_groups.items()):
        grouped.append({'key_m_a_d': list(key), 'case_count': len(members),
                        'products': [case['N'] for case in members],
                        'known_pairs_p_q': [[case['p'], case['q']] for case in members],
                        'product_bit_lengths': [case['product_bits'] for case in members],
                        'live_vertices': members[0]['live_vertices'],
                        'live_widths': members[0]['live_widths']})
    result = {
        'byline': 'Dom the Developer', 'passed': True,
        'scope': 'Forward-generated fixed prime-pair catalogue. Graph construction and transport use known words and q labels, never an unknown-product oracle.',
        'fixed_prime_groups': [{'b': b, 'primes': list(primes)} for b, primes in PRIME_GROUPS],
        'prime_cap': 63, 'maximum_operand_width': 6,
        'topology_convention': 'Source/acceptance and layers retained; bit labels ignored. Key(m,a,d) describes the single shared-prefix/branch/shared-suffix shape.',
        'common_mask_convention': 'One XOR bit per word position, used identically on both paths. Arbitrary branch-dependent relabellings are a broader operation.',
        'G_convention': 'G_N(z)=sum_{j=0}^{q-2}z^j, formed from the known generated smaller prime q.',
        'known_labels_used': True, 'blind_factor_recovery_claimed': False,
        'RSA_data_accessed': False, 'arbitrary_input_interface': False,
        'novelty_or_speed_claimed': False,
        'totals': {
            'forward_prime_pairs': len(cases),
            'pairs_by_operand_width': {str(b): len(group) for b, group in sorted(by_width.items())},
            'distinct_unlabelled_topologies': len(grouped),
            'distinct_labelled_languages': len(labelled_languages),
            'topology_groups_with_multiple_cases': sum(group['case_count'] > 1 for group in grouped),
            'largest_topology_group': max(group['case_count'] for group in grouped),
            'live_vertices_across_all_graphs': sum(case['live_vertices'] for case in cases),
            'all_word_language_validation_tests': sum(case['validation']['candidate_words_checked'] for case in cases),
            'same_width_graph_pair_comparisons': len(comparisons),
            'same_topology_comparisons': len(same_topology),
            'same_topology_and_product_bit_length_comparisons': sum(c['same_product_bit_length'] for c in same_topology),
            'common_layerwise_xor_comparisons': len(equal_xor),
            'same_topology_without_common_layerwise_xor': len(same_topology) - len(equal_xor),
            'consecutive_sorted_product_transitions': len(transitions),
            'same_width_consecutive_transitions': sum(t['same_operand_width'] for t in transitions),
            'cross_width_consecutive_transitions': sum(not t['same_operand_width'] for t in transitions),
            'consecutive_delta_q_signs': dict(delta_signs),
            'distinct_G_polynomials': len({case['q'] for case in cases}),
        },
        'cases': cases, 'topology_groups': grouped,
        'same_width_pair_comparisons': comparisons,
        'consecutive_sorted_N_transitions': transitions,
        'fixed_same_topology_collision_comparison_index': comparison_indices[(551, 667)],
        'fixed_common_xor_example_comparison_index': comparison_indices[(527, 551)],
        'telescoping_G_check': {'passed': True, 'first_N': cases[0]['N'], 'last_N': cases[-1]['N'],
                              'delta_q_sum': sum(t['delta_q'] for t in transitions),
                              'summed_difference_coefficients': telescoping},
        'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'environment': {'python': sys.version.split()[0], 'implementation': platform.python_implementation(),
                        'system': platform.system(), 'machine': platform.machine()},
        'elapsed_seconds_diagnostic_before_output': perf_counter() - started,
        'timing_scope': 'Diagnostic for this fixed forward census and validation; excludes final JSON serialization. Not a solver benchmark.',
    }
    (RESULT_DIR / 'results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'passed': True, 'totals': result['totals'],
                     'topology_groups': grouped,
                     'same_topology_collision': {'source_N': 551, 'target_N': 667,
                                                 'common_masks': collision['common_layerwise_xor_masks_as_unordered_language'],
                                                 'path_edits': collision['per_path_edits']},
                     'positive_common_mask': positive['canonical_common_mask']}, indent=2))


if __name__ == '__main__':
    main()
