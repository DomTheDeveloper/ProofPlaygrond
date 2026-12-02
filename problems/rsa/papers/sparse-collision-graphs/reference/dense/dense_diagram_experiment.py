"""Fixed N-only counting diagrams for odd moduli 1..255.

By Dom the Developer. No arbitrary-target CLI or factor-recovery routine.
Prime labels are generated only after construction, for a separate theorem check.
"""
from collections import Counter
from datetime import datetime, timezone
import gc
import hashlib
import json
from pathlib import Path
import platform
from statistics import median
import sys
from time import perf_counter_ns
import tracemalloc

MODULI = tuple(range(1,256,2))
ORDERS = ('x_then_y','y_then_x','interleaved_lsb','interleaved_msb',
          'interleaved_middle_out','interleaved_outside_in')


def variable_order(b,name):
    low=list(range(b)); high=list(reversed(low))
    if name=='x_then_y': return [('x',j) for j in high]+[('y',j) for j in high]
    if name=='y_then_x': return [('y',j) for j in high]+[('x',j) for j in high]
    if name=='interleaved_lsb': positions=low
    elif name=='interleaved_msb': positions=high
    elif name=='interleaved_middle_out':
        positions=sorted(low,key=lambda j:(abs(2*j-(b-1)),j))
    elif name=='interleaved_outside_in':
        positions=[]; left=0; right=b-1
        while left<=right:
            positions.append(left)
            if left!=right: positions.append(right)
            left,right=left+1,right-1
    else: raise ValueError(name)
    return [(axis,j) for j in positions for axis in ('x','y')]


def build_truth(n):
    if n not in MODULI: raise ValueError('Fixed bounded experiment only')
    b=(n-1).bit_length(); side=1<<b
    truth=bytearray(side*side)
    for x in range(n):
        xx=x*x; offset=x*side
        for y in range(n): truth[offset+y]=int((xx-y*y-1)%n==0)
    return b,side,truth


def reorder(side,truth,order):
    depth=len(order)
    b=(side-1).bit_length()
    assert depth==2*b and len(truth)==side*side
    assert len(set(order))==depth
    assert set(order)=={(axis,j) for axis in ('x','y') for j in range(b)}
    xs=[(j,1<<(depth-1-i)) for i,(axis,j) in enumerate(order) if axis=='x']
    ys=[(j,1<<(depth-1-i)) for i,(axis,j) in enumerate(order) if axis=='y']
    xi=[sum(w*((x>>j)&1) for j,w in xs) for x in range(side)]
    yi=[sum(w*((y>>j)&1) for j,w in ys) for y in range(side)]
    out=bytearray(side*side)
    for x in range(side):
        for y in range(side): out[xi[x]|yi[y]]=truth[x*side+y]
    return out


def compile_layered(truth,depth):
    terminal_values=sorted(set(truth))
    ids={v:i for i,v in enumerate(terminal_values)}
    current=[ids[v] for v in truth]
    layers=[None]*depth; pair_visits=0
    for level in reversed(range(depth)):
        unique={}; nodes=[]; parents=[]
        for i in range(0,len(current),2):
            pair=(current[i],current[i+1]); index=unique.get(pair)
            if index is None:
                index=len(nodes); unique[pair]=index; nodes.append(pair)
            parents.append(index)
        pair_visits+=len(parents); layers[level]=nodes; current=parents
    assert len(current)==1
    return {'layers':layers,'terminals':terminal_values,'root':current[0],
            'widths':[len(layer) for layer in layers]+[len(terminal_values)],
            'merge_pair_visits':pair_visits}


def count_graph(graph):
    counts=graph['terminals'][:]; additions=0
    for layer in reversed(graph['layers']):
        counts=[counts[a]+counts[b] for a,b in layer]
        additions+=len(layer)
    return counts[graph['root']],additions


def expand_graph(graph):
    funcs=[bytes((v,)) for v in graph['terminals']]; allocated=len(funcs)
    for layer in reversed(graph['layers']):
        funcs=[funcs[a]+funcs[b] for a,b in layer]
        allocated+=sum(map(len,funcs))
    return funcs[graph['root']],allocated


def reference_count(n):
    bins=[0]*n
    for x in range(n): bins[x*x % n]+=1
    return sum(bins[t]*bins[(t-1)%n] for t in range(n))


def graph_summary(graph):
    w=graph['widths']; nonterminal=sum(w[:-1])
    return {'layer_widths':w,'peak_layer_width':max(w),
            'reachable_layer_states':sum(w),'nonterminal_states':nonterminal,
            'transition_edges_with_multiplicity':2*nonterminal,
            'equal_child_nodes':sum(a==b for layer in graph['layers'] for a,b in layer),
            'terminal_states':len(graph['terminals']),
            'index_integer_fields_excluding_containers':2*nonterminal+len(graph['terminals'])+1}


def semiprime_labels():
    primes=[]
    for c in range(2,256):
        if all(c%p for p in primes if p*p<=c): primes.append(c)
    return {p*q:(p,q) for i,p in enumerate(primes) for q in primes[i+1:]
            if p%2 and q%2 and p*q<=255}


def memory_probe(n,name,expected):
    gc.collect(); tracemalloc.start(); start=perf_counter_ns()
    b,side,natural=build_truth(n)
    ordered=reorder(side,natural,variable_order(b,name))
    graph=compile_layered(ordered,2*b)
    count,_=count_graph(graph); expanded,_=expand_graph(graph)
    assert count==expected and expanded==ordered
    current,peak=tracemalloc.get_traced_memory(); elapsed=perf_counter_ns()-start
    tracemalloc.stop()
    return {'N':n,'order':name,'elapsed_with_tracing_ns':elapsed,
            'current_traced_python_bytes':current,'peak_traced_python_bytes':peak,
            'logical_index':graph_summary(graph),'truth_entries_per_vector':side*side,
            'scope':'Fresh N-only truth construction, reordering, compilation, counting and full expansion verification. Both truth vectors, graph and expanded vector remain alive at the reading. Batch results and scalar reference exist outside tracing. Python traced allocations only, not RSS or native totals. Reuses an existing input.'}


def main():
    if len(sys.argv)!=1: raise SystemExit('Fixed odd moduli 1..255; no arguments accepted.')
    began=datetime.now(timezone.utc).isoformat(); suite_start=perf_counter_ns()
    cases=[]; totals=Counter()
    for n in MODULI:
        case_start=perf_counter_ns(); start=perf_counter_ns()
        b=(n-1).bit_length(); orders={name:variable_order(b,name) for name in ORDERS}
        setup_ns=perf_counter_ns()-start
        start=perf_counter_ns(); b,side,natural=build_truth(n); truth_ns=perf_counter_ns()-start
        rows=[]
        for name in ORDERS:
            stage=perf_counter_ns()
            start=perf_counter_ns(); ordered=reorder(side,natural,orders[name]); reorder_ns=perf_counter_ns()-start
            start=perf_counter_ns(); graph=compile_layered(ordered,2*b); compile_ns=perf_counter_ns()-start
            start=perf_counter_ns(); count,adds=count_graph(graph); online_ns=perf_counter_ns()-start
            start=perf_counter_ns(); expanded,allocated=expand_graph(graph)
            assert expanded==ordered
            verify_ns=perf_counter_ns()-start
            rows.append({'order':name,'variables':orders[name],'count':count,**graph_summary(graph),
                         'merge_pair_visits':graph['merge_pair_visits'],'count_additions':adds,
                         'truth_assignments_verified':len(ordered),'expansion_bytes_constructed':allocated,
                         'time_ns':{'T_order_rearrangement':reorder_ns,'T_graph_compile':compile_ns,
                                    'T_online_count':online_ns,'T_full_function_verification':verify_ns,
                                    'T_order_stage_wall':perf_counter_ns()-stage}})
        start=perf_counter_ns(); reference=reference_count(n); reference_ns=perf_counter_ns()-start
        start=perf_counter_ns()
        for row in rows: assert row['count']==reference
        compare_ns=perf_counter_ns()-start
        for row in rows:
            tm=row['time_ns']
            tm['T_setup_charged']=setup_ns; tm['T_truth_construction_charged']=truth_ns
            tm['T_reference_construction_charged']=reference_ns
            tm['T_count_comparison_all_orders_charged']=compare_ns
            tm['T_first_answer']=setup_ns+truth_ns+tm['T_order_rearrangement']+tm['T_graph_compile']+tm['T_online_count']
            tm['T_first_validated']=tm['T_first_answer']+tm['T_full_function_verification']+reference_ns+compare_ns
        wall=perf_counter_ns()-case_start
        cases.append({'N':n,'bits_per_variable':b,'padded_side':side,
                      'full_truth_assignments':side*side,'true_domain_pair_predicates':n*n,
                      'truth_zero_initializations':side*side,'reference_count':reference,
                      'setup_ns':setup_ns,'truth_construction_ns':truth_ns,
                      'reference_construction_ns':reference_ns,'reference_compare_all_orders_ns':compare_ns,
                      'case_wall_ns':wall,'physical_batch_average_per_order_ns':wall/len(ORDERS),'orders':rows})
        totals['distinct_N_xy_truth_assignments']+=side*side
        totals['N_only_pair_predicates_for_truth']+=n*n
        totals['truth_zero_initializations']+=side*side
        totals['independent_histogram_sources']+=n; totals['independent_histogram_products']+=n
        totals['order_count_comparisons']+=len(ORDERS)
        totals['order_truth_assignment_comparisons']+=len(ORDERS)*side*side
        totals['order_merge_pair_visits']+=sum(row['merge_pair_visits'] for row in rows)
    main_ns=perf_counter_ns()-suite_start

    # Every constructor and count check has finished before these labels exist.
    start=perf_counter_ns(); labels=semiprime_labels(); rank_checks=[]
    for case in cases:
        n=case['N']
        if n not in labels: continue
        p,q=labels[n]
        numerator=(p+2+(1 if p%4==1 else -1))*(q+2+(1 if q%4==1 else -1))
        assert numerator%16==0
        k=numerator//16; observed={}
        for row in case['orders']:
            if row['order'] in ('x_then_y','y_then_x'):
                width=row['layer_widths'][case['bits_per_variable']]
                assert width==k+1
                observed[row['order']]=width
        assert 16*k>n
        rank_checks.append({'N':n,'post_construction_labels':[p,q],
                            'nonzero_row_types_and_rank':k,'expected_cut_states':k+1,
                            'observed_blocked_cut_states':observed})
    assert len(rank_checks)==46
    rank_ns=perf_counter_ns()-start
    def summarize(selected_cases):
        out={}
        for name in ORDERS:
            rows=[next(row for row in case['orders'] if row['order']==name) for case in selected_cases]
            states=[row['reachable_layer_states'] for row in rows]
            widths=[row['peak_layer_width'] for row in rows]
            wins=sum(row['reachable_layer_states']==min(a['reachable_layer_states'] for a in case['orders']) for row,case in zip(rows,selected_cases))
            out[name]={'sum_states':sum(states),'median_states':median(states),'max_states':max(states),
                       'max_state_moduli':[case['N'] for case,row in zip(selected_cases,rows) if row['reachable_layer_states']==max(states)],
                       'median_peak_width':median(widths),'max_peak_width':max(widths),
                       'tied_minimum_state_count_cases':wins,
                       'sum_first_answer_ns':sum(row['time_ns']['T_first_answer'] for row in rows),
                       'sum_first_validated_ns':sum(row['time_ns']['T_first_validated'] for row in rows)}
        return out
    summaries=summarize(cases)
    semiprime_summaries=summarize([case for case in cases if case['N'] in labels])
    largest=cases[-1]
    chosen=max(largest['orders'],key=lambda row:row['reachable_layer_states'])['order']
    memory_start=perf_counter_ns(); memory=memory_probe(255,chosen,largest['reference_count'])
    memory_ns=perf_counter_ns()-memory_start
    before_assembly_ns=perf_counter_ns()-suite_start
    result={'title':'Exact binary collision diagrams: fixed N-only experiment','author':'Dom the Developer',
            'status':'passed_with_declared_scope','created_at_utc':began,'python':platform.python_version(),
            'moduli':{'count':128,'minimum':1,'maximum':255,'rule':'Every odd N from 1 through 255'},
            'orders':list(ORDERS),'order_instances':768,'correctness_runs':1,
            'predicate':'x<N and y<N and (x*x-y*y-1)%N==0 on x,y<2^b, b=(N-1).bit_length()',
            'constructor_input':'N and the chosen variable order only. No primes, factors, totient, prior count, or supplied decomposition enter construction or counting.',
            'diagram_convention':'Canonical layered binary diagrams. Equal-child nodes are retained, and counting adds both child counts even when their IDs agree. States are reachable at their declared layer. These are not fully reduced OBDDs.',
            'validation':'Complete truth-vector reconstruction, plus independent N-only histogram count. Bounded prime labels are generated afterward only to check the separate blocked-order row-cut theorem.',
            'independence_note':'128 moduli, 768 order instances. Orders encode the same predicate and are not independent mathematical samples. Full truth totals include padded invalid assignments. Memory and row-cut checks reuse inputs.',
            'factor_recovery_trials':0,'cryptographic_size_evaluations':0,
            'cost_scope':'Truth construction is explicit and enumerative. It is shared physically across six orders of one modulus, but every hypothetical first answer charges it once. Graph compilation and counting are separate. First-validated costs include full-function verification, the histogram reference and comparisons. Single descriptive correctness run, not a speedup benchmark or asymptotic result.',
            'amortization':'For repeated evaluations of the SAME compiled N/predicate/order, average cost is (setup+truth construction+reordering+compilation+sum online and verification costs)/query count, with index and peak storage charged. No construction sharing across new moduli is assumed. Physical case_wall/6 is only a batch average across the six tested orders, not a same-diagram amortization claim.',
            'operation_totals':dict(totals),'post_construction_semiprime_checks':rank_checks,
            'order_summaries':summaries,'semiprime_order_summaries':semiprime_summaries,
            'timings_ns':{'main_cases_before_labels':main_ns,'post_construction_label_and_rank_checks':rank_ns,
                          'separate_memory_stage':memory_ns,'all_work_before_result_assembly':before_assembly_ns},
            'timing_note':'Stage times are nested; repeated hypothetical first-answer charges are not physical batch time. Overall boundary excludes result assembly and JSON serialization/writing.',
            'memory_probe_selection':'Order with greatest state count at N=255 in this fixed suite; not a claim of maximum traced memory over all orders or moduli.',
            'memory_probe':memory,
            'source_sha256':{'experiment/diagram_experiment.py':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
            'cases':cases}
    path=Path(__file__).with_name('diagram-results.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'moduli':128,'order_instances':768,
                      'operation_totals':dict(totals),'order_summaries':summaries,
                      'memory_probe':memory,'timings_ns':result['timings_ns'],'results_bytes':path.stat().st_size},indent=2))


if __name__=='__main__': main()
