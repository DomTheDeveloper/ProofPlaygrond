"""Exercise the optional atlas API and CLI without hidden-factor solver inputs."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ATLAS=HERE.parent/'atlas-maps'
sys.path.insert(0,str(ATLAS))
from geniustree import solve


def main():
    common=dict(sieve_index_limit=0,minus3_blocks=0,two_square_steps=0)
    assert 'sum_search' not in solve(10403,**common)
    examples=[]
    for n,low,high,expected in [(10403,204,216,(101,103)),(47897,430,446,(211,227))]:
        answer=solve(n,**common,sum_search_window=(low,high))['sum_search']
        assert answer['status']=='factor' and answer['pair']==expected
        examples.append({'N':n,'window':[low,high],'pair':answer['pair']})
    n=1000003*1000033
    answer=solve(n,**common,sum_search_window=(2000030,2000100),
                 sum_search_max_blocks=0)['sum_search']
    assert answer['status']=='unknown' and answer['blocks']==0 and answer['pair'] is None
    args=[sys.executable,str(ATLAS/'geniustree.py'),'47897','--sieve-index-limit','0',
          '--minus3-blocks','0','--two-square-steps','0','--sum-search-window','430','446']
    cli=json.loads(subprocess.check_output(args,text=True))
    assert cli['sum_search']['pair']==[211,227]
    bad=subprocess.run(args+['--sum-search-max-blocks','-1'],capture_output=True,text=True)
    assert bad.returncode==2 and 'nonnegative' in bad.stderr
    result={'status':'passed','examples':examples,'budget_abstention':'verified',
            'default_profile_unchanged_interface':True,'cli_verified':True,
            'negative_cli_budget_rejected':True,
            'source_sha256':{name:sha256((ATLAS/name).read_bytes()).hexdigest()
                             for name in ('geniustree.py','sum_extraction.py')}}
    target=HERE.parents[1]/'artifacts/missing-sum-extraction/integration-checks.json'
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
