"""Reproduce the recorded, bounded RSA-280 smoothness/ECM extension.

Public input: the RSA-280 integer in the repository archive. The search API gets
only that integer and the fixed numerical parameters below, never factor labels.
Default wall cap is 60 seconds. No network, external service, or hidden fallback.
"""
from pathlib import Path
import argparse
import hashlib
import json
from time import perf_counter

from target_portfolio import factor_portfolio

RSA=Path(__file__).resolve().parents[2]
ARTIFACTS=RSA/'artifacts/missing-sum-extraction'
PARAMETERS=dict(B1=30000,B2=3000000,bases=(2,3,5),lucas_parameters=(5,7),
                ecm_B1=20000,ecm_B2=200000,ecm_curves=16)
OVERLAP_NOTE=(
    'The earlier base-2 p-1 B1=1,000,000 checkpoint already covers stage-one '
    'and single-extra-prime orders below 1,000,000. New stage2 primes greater '
    'than 1,000,000 are complementary. Other prior bases had B1=20,000/'
    'B2=1,000,000; the present B1=30,000 is larger and the new Lucas parameters '
    'are 5 and 7. ECM bounds differ, so SHA256-derived seeds and curves differ. '
    'Recomputed overlap is charged as work, not claimed as fresh exclusion.')


def run(seconds=60.0,inputs=ARTIFACTS/'rsa-values.json',output=ARTIFACTS/'target-portfolio-extension.json'):
    values=json.loads(inputs.read_text())
    n=int(values['280'][0])
    start=perf_counter()
    answer=factor_portfolio(n,seconds=seconds,**PARAMETERS)
    report=dict(label='RSA-280',result=answer,initial_pass_artifact='target-portfolio.json',
                prior_range_note=OVERLAP_NOTE,elapsed_seconds=perf_counter()-start,
                parameters=PARAMETERS,seconds_budget=seconds,
                input_sha256=hashlib.sha256(inputs.read_bytes()).hexdigest(),
                reproduction_driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=answer['status'],pair=answer['pair'],
                          elapsed_seconds=report['elapsed_seconds'],
                          attempts=len(answer['attempts']),
                          single_curve_calls_completed=sum(a.get('curves_completed',0) for a in answer['attempts'])),indent=2))
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds',type=float,default=60.0)
    parser.add_argument('--inputs',type=Path,default=ARTIFACTS/'rsa-values.json')
    parser.add_argument('--output',type=Path,default=ARTIFACTS/'target-portfolio-extension.json')
    args=parser.parse_args()
    run(args.seconds,args.inputs,args.output)
