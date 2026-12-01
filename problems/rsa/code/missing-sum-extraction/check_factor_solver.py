"""Check the public solve(N, factor_search=True) orchestration and budgets."""
from dataclasses import replace
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
ATLAS=HERE.parent/"atlas-maps"
RSA=HERE.parents[1]
sys.path.insert(0,str(ATLAS))
from geniustree import solve
from solve_factor import FactorPlan
from sum_extraction import StreamingIndex


def main():
    start=perf_counter_ns()
    baseline=FactorPlan(window_count=0,multipliers=(),smoothness_seconds=0)
    rows=[]
    for n,pair,method in ((47897,(211,227),"direct_fermat"),
                          (10403,(101,103),"direct_fermat"),
                          (10201,(101,101),"perfect_square"),
                          (2000006,(2,1000003),"small_divisor")):
        # These successful routes must return before any packed-index creation.
        with patch("solve_factor.StreamingIndex",side_effect=AssertionError("unexpected index construction")):
            answer=solve(n,factor_search=True,factor_plan=baseline)
        assert answer["pair"]==pair and answer["method"]==method
        assert answer["build_ns"]==0 and answer["attempts"]==[]
        rows.append(answer)
    small_domain=0
    zero=replace(baseline,max_blocks=0,max_squares=0,direct_squares=0)
    for n in range(4,501):
        composite=any(n%d==0 for d in range(2,isqrt(n)+1))
        answer=solve(n,factor_search=True,factor_plan=zero)
        assert (answer["status"]=="factor")==composite
        if answer["pair"]:
            q,p=answer["pair"]
            assert 1<q<=p and p*q==n
        assert answer["blocks"]==answer["square_tests"]==0
        small_domain+=1
    shared=StreamingIndex()
    budget_checks=0
    for blocks in (0,1,3,8):
        for squares in (0,1,4,16):
            plan=replace(baseline,window_count=2,window_bits=14,max_blocks=blocks,
                         max_squares=squares,direct_squares=2,
                         multipliers=(3,5,7,15),multiplier_half_sum_steps=4096)
            answer=solve(10007*17011,factor_search=True,factor_plan=plan,factor_index=shared)
            assert answer["blocks"]<=blocks and answer["square_tests"]<=squares
            assert answer["remaining_block_budget"]==blocks-answer["blocks"]
            assert answer["remaining_square_budget"]==squares-answer["square_tests"]
            assert answer["build_ns"]==0
            if answer["pair"]:
                assert answer["pair"][0]*answer["pair"][1]==10007*17011
            assert answer["total_ns"]==answer["build_ns"]+answer["setup_ns"]+answer["online_ns"]+answer["verify_ns"]
            budget_checks+=1
    # A fixed public multiplier policy, with no sum/ratio hints passed to solve.
    from sympy import nextprime
    q=1000003
    p=int(nextprime(5*q//3))
    plan=replace(baseline,direct_squares=0,multipliers=tuple(range(3,64,2)),
                 multiplier_half_sum_steps=4096,max_blocks=4096)
    multiplier=solve(p*q,factor_search=True,factor_plan=plan,factor_index=shared)
    assert multiplier["pair"]==tuple(sorted((p,q))) and multiplier["method"]=="multiplier_sum"
    assert multiplier["attempts"][-1]["result"]["multiplier"]==15
    # Force only the complementary smoothness route; labels stay in this harness.
    plan=replace(zero,smoothness_seconds=2.0)
    smooth=solve(257*1000003,factor_search=True,factor_plan=plan)
    assert smooth["pair"]==(257,1000003) and smooth["method"]=="smoothness_curves"
    source_names=("geniustree.py","solve_factor.py","sum_extraction.py")
    invalid_checks=0
    for changes in ({"dyadic_bits":10.0},{"triadic_power":True},{"max_blocks":True},
                    {"max_squares":-1},{"smoothness_seconds":float("nan")},
                    {"multipliers":(2,)},{"multipliers":(3,3)}):
        try:
            solve(101,factor_search=True,factor_plan=replace(baseline,**changes))
        except ValueError:
            invalid_checks+=1
        else:
            raise AssertionError(("invalid plan accepted",changes))
    common=dict(sieve_index_limit=0,minus3_blocks=0,two_square_steps=0)
    old=solve(10403,**common)
    assert "A_catalog" in old and "sum_search" not in old
    old_search=solve(10403,**common,sum_search_window=(204,216))
    assert old_search["sum_search"]["pair"]==(101,103)
    cli=json.loads(subprocess.check_output([sys.executable,str(ATLAS/"geniustree.py"),
             "47897","--factor-search","--factor-smoothness-seconds","0"],text=True))
    assert cli["pair"]==[211,227] and cli["method"]=="direct_fermat"
    bad=subprocess.run([sys.executable,str(ATLAS/"geniustree.py"),"47897","--factor-search",
                        "--factor-max-squares","-1"],capture_output=True,text=True)
    assert bad.returncode==2 and "nonnegative" in bad.stderr
    result={"status":"passed","early_stop_examples":rows,"small_domain_cases":small_domain,
            "budget_cases":budget_checks,"invalid_plan_cases":invalid_checks,
            "multiplier_route":multiplier,"smoothness_route":smooth,
            "legacy_profile_preserved":True,"legacy_interval_search_preserved":True,
            "cli_verified":True,"invalid_cli_rejected":True,
            "elapsed_ns":perf_counter_ns()-start,
            "source_sha256":{name:sha256((ATLAS/name).read_bytes()).hexdigest() for name in source_names},
            "auxiliary_sha256":{name:sha256((HERE/name).read_bytes()).hexdigest()
                                for name in ("multiplier_search.py","target_portfolio.py",Path(__file__).name)}}
    dest=RSA/"artifacts/missing-sum-extraction/solver-checks.json"
    dest.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"status":result["status"],"small_domain_cases":small_domain,
                      "budget_cases":budget_checks,"invalid_plan_cases":invalid_checks,
                      "multiplier_pair":multiplier["pair"],"smoothness_pair":smooth["pair"],
                      "elapsed_seconds":result["elapsed_ns"]/1e9},indent=2))


if __name__=="__main__":main()
