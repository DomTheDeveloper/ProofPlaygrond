"""Independent bounded algebra audit, by Dom the Developer; no timing."""
from collections import Counter
from itertools import product
import hashlib,json,platform,random,sys
from math import gcd,prod
from pathlib import Path
from box_product import (BoxCounts,OperationCounts,PolynomialKernel,
                         box_value,box_product,_evaluate_chunks)
from rectangular_product import rectangular_value
H=Path(__file__).resolve().parent

def power_oracle(n,c,bases,lengths):
    answer=1
    for indices in product(*(range(size) for size in lengths)):
        weight=c%n
        for base,exponent in zip(bases,indices):
            weight=weight*pow(base,exponent,n)%n
        answer=answer*(1-weight)%n
    return answer

def direct_three_loops(n,c,bases,lengths):
    bases=tuple(x%n for x in bases)+(1,)*(3-len(bases))
    lengths=tuple(lengths)+(1,)*(3-len(lengths))
    u,v,w=bases; A,B,C=lengths
    answer=1; outer=c%n
    for i in range(A):
        middle=outer
        for j in range(B):
            inner=middle
            for k in range(C):
                answer=answer*(1-inner)%n
                if k+1<C: inner=inner*w%n
            if j+1<B: middle=middle*v%n
        if i+1<A: outer=outer*u%n
    return answer

class TracedKernel(PolynomialKernel):
    def __init__(self,n,stats):
        super().__init__(n,stats); self.scalar_calls=0
    def scalar_product(self,a,b):
        self.scalar_calls+=1
        return super().scalar_product(a,b)

def counted_case(n,c,bases,lengths,expected):
    bc,kc=BoxCounts(),OperationCounts(); kernel=TracedKernel(n,kc)
    assert box_product(kernel,c,bases,lengths,stats=bc)==expected
    local=sum(getattr(bc,k) for k in ('baby_weight_products','giant_weight_products',
        'output_products','power_products','tail_argument_products','tail_result_products'))
    assert local==kernel.scalar_calls and kc.gcd_calls==0
    assert kc.product_tree_builds==bc.baby_tree_builds+bc.evaluation_chunks
    assert kc.multipoint_calls==bc.evaluation_chunks
    assert kc.product_tree_leaves==bc.baby_weights+bc.giant_points
    assert bc.baby_weight_products==bc.baby_weights-bc.baby_tree_builds
    assert bc.giant_weight_products==bc.giant_points-bc.baby_tree_builds
    assert bc.output_products==bc.giant_points
    assert bc.tail_strips==bc.tail_argument_products==bc.tail_result_products
    assert bc.tail_strips+1==bc.recursive_nodes
    assert bc.max_depth==bc.tail_strips
    assert bc.baby_tree_builds==bc.recursive_nodes-bc.empty_boxes-bc.singleton_boxes
    assert bc.max_depth<=prod(lengths).bit_length()
    assert bc.max_baby_degree<=1024 and bc.max_chunk_points<=2048
    assert bc.evaluation_chunks<=2*bc.baby_tree_builds
    return {'box_counts':bc.to_dict(),'kernel_counts':kc.to_dict(),
            'traced_scalar_calls':kernel.scalar_calls}

def main():
    counts=Counter()
    for n in [4,6,8,9,15,16]:
        for dimension in range(4):
            patterns=sorted(set([(0,)*dimension,(1,)*dimension,
                                 tuple(range(2,2+dimension)),(n-1,)*dimension]))
            shapes=list(product(range(5-dimension),repeat=dimension))
            for bases in patterns:
                for c in sorted(set([0,1,n//2,n-1])):
                    for lengths in shapes:
                        expected=power_oracle(n,c,bases,lengths)
                        assert direct_three_loops(n,c,bases,lengths)==expected
                        assert box_value(n,c,bases,lengths)==expected
                        counts['exhaustive_power_oracle_cases']+=1
                        counts['zero_dimensional_cases']+=dimension==0
                        counts['empty_cases']+=0 in lengths
                        counts['nonunit_base_cases']+=any(gcd(x,n)!=1 for x in bases)
                        counts['nonunit_c_cases']+=gcd(c,n)!=1
    rng=random.Random(20261202)
    for _ in range(300):
        n=rng.choice([12,18,24,32,45,64,81,100,121,143,225,256,899])
        dimension=rng.randrange(4)
        bases=tuple(rng.randrange(-2*n,2*n+1) for _ in range(dimension))
        lengths=tuple(rng.randrange(10) for _ in range(dimension))
        c=rng.randrange(-2*n,2*n+1)
        expected=power_oracle(n,c,bases,lengths)
        counted_case(n,c,bases,lengths,expected)
        assert box_value(n,c,tuple(reversed(bases)),tuple(reversed(lengths)))==expected
        counts['signed_random_power_cases']+=1
        counts['axis_reversal_checks']+=1
        counts['counter_reconciliations']+=1
    for _ in range(40):
        n=rng.choice([15,21,35,49,81,143])
        units=[x for x in range(1,n) if gcd(x,n)==1]
        u,v=rng.choice(units),rng.choice(units)
        c=rng.randrange(n); A,B=rng.randrange(1,12),rng.randrange(1,31)
        expected=power_oracle(n,c,(u,v),(A,B))
        assert rectangular_value(n,c,u,v,A,B)==expected
        assert box_value(n,c,(u,v),(A,B))==expected
        counts['unchanged_rectangle_agreements']+=1
    for n in [8,12,15,25,35]:
        coefficients=[1,2,0,3,4]
        points=[(k*k+2*k)%n for k in range(101)]
        expected=1
        for x in points:
            y=0
            for a in reversed(coefficients): y=(y*x+a)%n
            expected=expected*y%n
        for chunk in [1,7,32,101]:
            bc,kc=BoxCounts(),OperationCounts()
            value=_evaluate_chunks(PolynomialKernel(n,kc),coefficients,iter(points),bc,chunk)
            assert value==expected and bc.output_products==len(points)
            assert bc.evaluation_chunks==(len(points)+chunk-1)//chunk
            counts['arbitrary_point_chunk_checks']+=1

    large=[]
    shapes=[(1,1,1<<20),(1<<20,1,1),(1024,1024,1),(64,128,128),
            (100,100,100),(13,79,997),(65,127,127),(101,101,101)]
    for lengths in shapes:
        n,c,bases=1000036000099,5,(4,9,16)
        expected=direct_three_loops(n,c,bases,lengths)
        detail=counted_case(n,c,bases,lengths,expected)
        large.append({'N':n,'c':c,'bases':bases,'lengths':lengths,
                      'volume':prod(lengths),'result':expected,**detail})
        counts['full_cap_or_near_cap_cases']+=1
        counts['counter_reconciliations']+=1
    for n,c,bases,lengths in [
        (1<<40,1<<20,(2,0,3),(31,127,257)),
        (16,4,(0,2,4),(3,5,7)),(12,6,(2,3,0),(13,17,19)),
        (8,3,(0,2,4),(0,1<<20,1)),(35,5,(),()),
    ]:
        expected=direct_three_loops(n,c,bases,lengths)
        detail=counted_case(n,c,bases,lengths,expected)
        large.append({'N':n,'c':c,'bases':bases,'lengths':lengths,
                      'volume':prod(lengths),'result':expected,**detail})
        counts['targeted_nonunit_boundary_cases']+=1
        counts['counter_reconciliations']+=1
    invalid=[(1,1,(),()),((1<<40)+1,1,(2,),(1,)),
             (35,1,(2,3),(1,)),(35,1,(2,3,4,5),(1,1,1,1)),
             (35,1,(2,),(-1,)),(35,1,(2,),((1<<20)+1,)),
             (35,1,(2,3),(1025,1024)),(35,True,(2,),(1,)),
             (35,1,(False,),(1,)),(35,1,(2,),(True,)),
             (35,1.0,(2,),(1,)),(35,1,'2',(1,))]
    for args in invalid:
        try: box_value(*args)
        except (TypeError,ValueError): counts['invalid_input_rejections']+=1
        else: raise AssertionError(('invalid input accepted',args))
    for chunk in [0,2049]:
        try: _evaluate_chunks(PolynomialKernel(35),[1,2],[0],None,chunk)
        except ValueError: counts['invalid_chunk_rejections']+=1
        else: raise AssertionError('Invalid chunk accepted.')
    digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    frozen=json.loads((H/'rectangular_freeze.json').read_text())
    for relative,expected in frozen['source_sha256'].items():
        assert digest(H.parent/relative)==expected
    paths=[H/'box_product.py',H/'box_product_audit.py',
           H.parent/'evaluator_batch'/'batch_kernel.py']
    report={'author':'Dom the Developer','all_passed':True,
            'timings_collected':False,'factor_recovery_attempted':False,
            'python':sys.version,'platform':platform.platform(),
            'counts':dict(counts),'cases':large,'frozen_rectangle_files_unchanged':True,
            'source_sha256':{str(p.relative_to(H.parent)):digest(p) for p in paths}}
    (H/'box_product_audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'all_passed':True,'counts':dict(counts),
                      'max_observed_depth':max(row['box_counts']['max_depth'] for row in large),
                      'source_sha256':report['source_sha256']}))

if __name__=='__main__': main()
