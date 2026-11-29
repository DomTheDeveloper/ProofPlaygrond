"""Apply the same single real sample to the historical equal-prime-count midpoint brackets."""
from collections import Counter
from experiment import read,save
from scalar_phase import first_decision


def run():
    public=read('archived-products'); cuts=read('archived-rank-cutoffs')
    measured=read('archived-scalar-results'); out={}
    for key,raw in public.items():
        n=int(raw); lo,hi=map(int,[cuts[key]['lo'],cuts[key]['hi']]); r=measured[key]['first']['128']['value']
        lower,delta_lo=first_decision(n,lo,r,128); upper,delta_hi=first_decision(n,hi,r,128)
        out[key]={'value_times_128':r,'direction':lower if lower==upper else 'undecided',
                  'gap_at_low':delta_lo,'gap_at_high':delta_hi}
    truth=read('archived-answers')
    for k,v in out.items():
        p=int(truth[k][0]);expected='left' if p<int(cuts[k]['lo']) else 'right' if p>int(cuts[k]['hi']) else 'unknown'
        assert v['direction'] in [expected,'undecided']
    save('archived-scalar-rank',out);print(Counter(v['direction'] for v in out.values()))


if __name__=='__main__':
    run()
