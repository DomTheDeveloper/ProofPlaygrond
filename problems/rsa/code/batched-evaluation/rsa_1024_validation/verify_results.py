"""Author: Dom the Developer. Truth opened only after all attempts finish."""
import hashlib,json,math,sys
from pathlib import Path
from sympy import isprime
from generate_corpus import strong
H=Path(__file__).resolve().parent
def main():
    attempts=json.loads((H/'attempts.json').read_text())
    assert attempts['completed'] and len(attempts['records'])==10
    commitment=json.loads((H/'pre_attempt_commitment.json').read_text())
    raw=(H/'private_truth.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==commitment['truth_sha256']
    truth=json.loads(raw)['records']
    (H/'truth_exposed.marker').write_text('All10 attempts completed before this truth read.\n')
    plan=json.loads((H/'experiment_plan.json').read_text())
    public=json.loads((H/'public_corpus.json').read_text());out=[]
    for known,attempt,pub in zip(truth,attempts['records'],public):
        n,p,q=map(int,(known['N'],known['p'],known['q']))
        assert p*q==n and n.bit_length()==1024 and p.bit_length()==q.bit_length()==512
        assert pub['N']==known['N'] and isprime(p) and isprime(q)
        assert len(known['p_mr_bases'])==len(known['q_mr_bases'])==64
        assert all(strong(p,int(a)) for a in known['p_mr_bases'])
        assert all(strong(q,int(a)) for a in known['q_mr_bases'])
        factor=int(attempt['factor']) if attempt.get('factor') else None
        assert factor is None or (1<factor<n and n%factor==0 and factor in (p,q))
        windows={x['M']:x for x in attempt.get('windows',[])};coverage=[]
        for M in plan['multipliers']:
            base=math.isqrt(4*M*n);base+=base*base<4*M*n
            base+=(base%2)!=((M+1)%2)
            target,a,b=min((a*q+(M//a)*p,a,M//a) for a in range(1,M+1)
                           if M%a==0 and math.gcd(a,M//a)==1)
            assert target>=base and (target-base)%2==0
            offset=(target-base)//2;tested=windows.get(M,{}).get('tested',0)
            coverage.append({'M':M,'a':a,'b':b,'nearest_true_S':str(target),
                             'required_candidate_index':str(offset),'index_bit_length':offset.bit_length(),
                             'confirmed_tested_candidates':tested,'inside_confirmed_window':offset<tested})
        nearest=min(coverage,key=lambda x:int(x['required_candidate_index']))
        out.append({'id':known['id'],'N':known['N'],'factor_found':factor is not None,
                    'returned_factor_verified':factor is None or factor in (p,q),
                    'probable_prime_transcripts_replayed':True,'prefix_below_q':q>plan['prefix_terms'],
                    'nearest_frozen_multiplier':nearest['M'],
                    'nearest_required_candidate_index':nearest['required_candidate_index'],
                    'nearest_index_bit_length':nearest['index_bit_length'],
                    'fermat_required_index':coverage[0]['required_candidate_index'],
                    'posthoc_coverage':coverage})
    for directory in ['evaluator_batch','evaluator_joint','evaluator']:
        sys.path.insert(0,str(H.parent/directory))
    from batch_kernel import PolynomialKernel
    from joint_evaluator import joint_pointwise
    from weighted_floor_evaluator import weighted_floor_sum
    rejections={name:0 for name in ['batch_kernel','joint_pointwise','weighted_floor']}
    for row in public:
        n=int(row['N'])
        for name,call in [('batch_kernel',PolynomialKernel),('joint_pointwise',joint_pointwise),
                          ('weighted_floor',weighted_floor_sum)]:
            try:call(n)
            except ValueError:rejections[name]+=1
            else:raise AssertionError('A bounded kernel accepted a large N.')
    report={'author':'Dom the Developer','posthoc_only':True,'fed_back_to_attempts':False,
            'primality':'probable, not certified','records':out,'legacy_input_rejections':rejections,
            'found':sum(r['factor_found'] for r in out),'cases':10,
            'worker_counts_exact':all(r.get('counts_exact') for r in attempts['records'])}
    (H/'verification_and_posthoc.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'verified_cases':10,'factors_found':report['found'],
                      'legacy_rejections':rejections,
                      'nearest_index_bits':[r['nearest_index_bit_length'] for r in out]}))
if __name__=='__main__':main()
