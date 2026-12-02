#!/usr/bin/env python3
"""Compare direct extraction with frozen bisection cases, without rerunning it.

Public byline: Dom the Developer.
"""
from dataclasses import asdict
import argparse,hashlib,json,statistics,time
from pathlib import Path
from affine_minimum import MinimumWork,first_rectangle_witness

HERE=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference',type=Path,default=HERE/'affine-count-audit.json')
    parser.add_argument('--output',type=Path,default=HERE/'witness-method-comparison.json')
    args=parser.parse_args()
    old_path=args.reference
    old=json.loads(old_path.read_text())
    rows=[]
    for r in old['large']['rows']:
        case=r['inputs_and_results'][0];M=1<<r['modulus_exponent_bits']
        call_args=[M]+[int(case[k],16) for k in ['A_hex','B_hex','left_hex','right_hex','low_hex','high_hex']]
        expected=(int(case['witness_u_hex'],16),int(case['witness_v_hex'],16))
        work=MinimumWork();assert first_rectangle_witness(*call_args,work)==expected
        ts=[]
        for _ in range(7):
            start=time.perf_counter_ns();got=first_rectangle_witness(*call_args);ts.append(time.perf_counter_ns()-start)
            assert got==expected
        row=dict(modulus_exponent_bits=r['modulus_exponent_bits'],
            exactly_same_witness=True,archived_bisection_ns=case['witness_ns'],
            direct_median_ns=statistics.median(ts),direct_min_ns=min(ts),
            direct_max_ns=max(ts),direct_work=asdict(work),
            bisection_work=case['witness_work'],repetitions=7)
        rows.append(row)
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    receipt=dict(public_byline='Dom the Developer',all_verified=True,
        archived_bisection_receipt_sha256=sha(old_path),
        direct_source_sha256=sha(HERE/'affine_minimum.py'),
        comparison_source_sha256=sha(Path(__file__)),rows=rows,
        scope='Same-input exact affine-rectangle witness comparison. Bisection timings are from the earlier archived run; direct times are seven later evaluations. No factor-recovery timing or asymptotic inference from timing ratios.')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(rows[-4:],indent=2))


if __name__=='__main__':main()
