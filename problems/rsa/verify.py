"""Check all seven research volumes against finite data or exact arithmetic."""
import argparse,csv,json,sys,subprocess,tempfile
from collections import Counter
from fractions import Fraction
from importlib.util import spec_from_file_location,module_from_spec
from itertools import product
from math import comb
from pathlib import Path

ROOT=Path(__file__).resolve().parent
def read_csv(path):
    with (ROOT/path).open() as f: return list(csv.DictReader(f))
def load_module(file):
    path=ROOT/file
    spec=spec_from_file_location(path.stem,path)
    m=module_from_spec(spec);spec.loader.exec_module(m);return m
def jsonfile(name):
    return json.loads((ROOT/name).read_text())

def check(full):
    report={}
    labels=[]
    for x,y in product(range(2),repeat=2):
        n=1297*(1+4*x+16*y)
        got=n//4**3%4,n//4**6%4
        assert got==(x,x+y)
        labels.append(got)
    report['missing_digits']={'target_blocks':labels,'solutions':labels.count((1,1))}
    bounds=load_module('middle-bits/data/window_bound.py')
    cases=[(12,768,512,77),(24,768,512,65),(12,736,576,29),(12,192,832,44),(24,192,832,32),(12,128,896,12)]
    for h,k,b,e in cases:
        assert bounds.power_certificate(h,10,k,b)==e
        assert bounds.middle_tv_squared(h,10,k,b)*2**(2*e)<1
    assert bounds.high_only_cap(12)+Fraction(1,2**77)<Fraction(748,100000)
    small=load_module('middle-bits/data/small_windows.py')
    for row in read_csv('middle-bits/data/small-windows.csv'):
        assert list(small.population(int(row['width'])))==list(map(int,row.values()))
    report['middle_bits']={'gain_exponents':[c[-1] for c in cases],'population_cap_percent':'<0.748','finite_populations':7}
    subprocess.run([sys.executable,ROOT/'prefix-baselines/data/verify_bins.py'],check=True,capture_output=True)
    scores=jsonfile('prefix-baselines/data/scores.json')
    assert jsonfile('prefix-baselines/data/either_2048_counts.json')==[116223,1178,1737]
    assert scores['named_larger_2048']['all_bits']-scores['named_larger_2048']['head_only']==-7
    report['prefix_baselines']={'compatible_product_sizes':8,'either_factor_68_hits':[1227,1757],'either_factor_2048_hits':[1178,1737],'designated_prime_2048_hits':[902,895],'cohort_evidence':'archived records'}
    for name in ('band','separated'):
        pair=jsonfile('sawtooth/data/'+name+'.json')
        for side in ('left','right'):
            assert pair[side+'_p']*pair[side+'_q']==pair[side+'_N']
            assert pair[side+'_N'].bit_length()==2048
        assert max(pair['left_p'],pair['left_q'])<pair['fourth_bit_cut']<=max(pair['right_p'],pair['right_q'])
        assert pair['left_N']^pair['right_N']==1<<pair['product_xor_bit']
    report['sawtooth']={'public_witness_pairs':2}
    trials=read_csv('sawtooth/data/blind-cohorts.csv')
    assert len({row['case_id'] for row in trials})==115
    small=[r for r in trials if int(r['product_bits'])<2048 and r['generation']=='independent']
    large=[r for r in trials if int(r['product_bits'])==2048 and r['generation']=='independent']
    designed=[r for r in trials if int(r['product_bits'])==2048 and r['generation']!='independent']
    outcomes=[[sum(int(r['recovered']) for r in group),len(group)] for group in (small,large,designed)]
    assert outcomes==[[75,75],[0,24],[16,16]]
    cases=read_csv('sawtooth/data/constructed-products.csv')
    assert len(cases)==len({int(r['product']) for r in cases})==41
    for row in cases:
        n,a,b=(int(row[k]) for k in ('product','factor_a','factor_b'))
        assert a!=b and a*b==n and n.bit_length()==2048 and a.bit_length()==b.bit_length()==1024
    report['sawtooth']['archived_blind_cohorts']={'small_independent':outcomes[0],'full_width_independent':outcomes[1],'full_width_designed':outcomes[2]}
    report['sawtooth']['distinct_constructed_products_rechecked']=len(cases)
    if full:
        with tempfile.TemporaryDirectory() as td:
            exe=Path(td)/'census'
            subprocess.run(['c++','-std=c++17','-O2',ROOT/'sawtooth/data/count_rows.cpp','-o',exe],check=True)
            rec=list(csv.DictReader(subprocess.check_output([exe],text=True).splitlines()))
        orig=read_csv('sawtooth/data/finite-row-counts.csv')
        for a,b in zip(rec,orig,strict=True): assert all(a[k]==b[k] for k in a)
        report['sawtooth']['independent_censuses']=len(rec)
        report['sawtooth']['largest']=rec[-1]
        report['sawtooth']['primality_and_gap_certificates']=subprocess.check_output([sys.executable,ROOT/'sawtooth/data/verify_fixed.py'],text=True).splitlines()
    geo=load_module('main/product-hulls/data/finite_face.py')
    rows=list(geo.rows())
    assert rows==[list(map(int,r.values())) for r in read_csv('main/product-hulls/data/finite-face.csv')]
    assert sum(r[-1]==0 for r in rows)==4
    P=30073815041;qs=[65537,5,32833,16453]
    assert geo.prime(P) and all(geo.prime(q) for q in qs)
    assert [((P*q)>>26)&1 for q in qs]==[0,0,0,1]
    report['product_hulls']={'pair_lifts':16,'face_vertices':4,'public_prime':P}
    checks=[]
    for q,p in [(3,5),(5,7),(7,11),(11,13),(13,19),(17,23),(19,31),(23,29)]:
        n=p*q;c=sum(comb(n,j)%n!=0 for j in range((n+1)//2))
        assert c==p-(q-1)//2 and q*q+(2*c-1)*q==2*n
        for k in range(1,7):
            m=2**(k+1)
            assert [x for x in range(1,m,2) if (x*x+(2*c-1)*x-2*n)%m==0]==[q%m]
        checks.append([q,p,n,c])
    report['pascal']={'direct_counts':checks,'tested_precisions':6}
    hits=[]
    for ell in range(1,11):
        m=2**ell;total=0
        for t in range(m):
            words=Counter(a^((t-a)%m) for a in range(m));d=(t+1)%m
            assert sum(n for x,n in words.items() if x<m//2)==2*min(d,m-d)
            total+=max(words.values())
        hits.append(total)
    assert hits==[4,12,40,128,416,1344,4352,14080,45568,147456]
    row=next(r for r in read_csv('carries/data/checkpoint-scores.csv') if (r['cohort'],r['group'],r['method'])==('fresh','all','opt95'))
    assert (int(row['whole_hits']),int(row['ordinary_q_hits']),int(row['total_positions']))==(4750,41,49751)
    report['carries']={'exponent_full_word_hits':hits,'at_width_ten_pairs':1048576,'checkpoint_relations_hits':4750,'ordinary_hits':41}
    return report

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--full',action='store_true');ap.add_argument('--output',type=Path);a=ap.parse_args()
    result=json.dumps(check(a.full),indent=2)+'\n'
    if a.output:a.output.write_text(result)
    else:print(result,end='')
