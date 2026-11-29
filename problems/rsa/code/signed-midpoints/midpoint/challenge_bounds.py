"""Verify finite integer intervals and local bounds on the published RSA-2048 challenge number."""
from math import isqrt, log2
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess
from public_geometry import first_cuts,geometric_cut,crt_plan,local_counts,side_intervals,half_limit

ROOT=Path(__file__).resolve().parent


def main():
    n=int((ROOT/"rsa2048.txt").read_text())
    assert n.bit_length()==2048 and len(str(n))==617
    r,u,t,t1,t2=first_cuts(n)
    G=1<<34
    f=half_limit(n,t)
    starts={"diagonal":r+1,"arithmetic":f-G//2+1}
    with TemporaryDirectory() as td:
        exe=Path(td)/"sum-residues"
        subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"half_sum_sieve.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        rscan=subprocess.run([exe],input="".join(f"{tag} {n} {lo} {G}\n" for tag,lo in starts.items()),capture_output=True,text=True,check=True)
    asc={}
    for line in rscan.stdout.splitlines():
        a=line.split();assert len(a)==11 and int(a[10])==0
        asc[a[0]]={"start_half_sum":str(starts[a[0]]),"positions":G,"largest_odd_prime":int(a[2]),
                   "surviving_after_64_and_27":int(a[3]),"surviving_after_47":int(a[6]),"final_survivors":int(a[10])}
    def upper_root(h):return h+isqrt(h*h-n)
    def lower_root(h):
        z=isqrt(h*h-n)
        return h+z+int(z*z!=h*h-n)
    low_bound=lower_root(starts["diagonal"]+G)
    allowed_left=upper_root(starts["arithmetic"]-1)
    allowed_right=lower_root(starts["arithmetic"]+G)
    c,_=local_counts(n,crt_plan(719),side_intervals(n,u,t))
    out={"N":str(n),"number_source":"https://en.wikipedia.org/wiki/RSA_numbers#RSA-2048","balanced_upper_bound":str(u),
         "floor_sqrt":str(r),"arithmetic_midpoint":str(t),"geometric_midpoint":str(t1),
         "first_geometric_decision":list(geometric_cut(n))[:2],
         "raw_second_log_half_sums_log2":log2(half_limit(n,t2)-half_limit(n,t1)),
         "public_interval_checks":asc,"global_p_lower_bound":str(low_bound),
         "lower_bound_offset_over_floor_sqrt_log2":log2(low_bound-r),
         "largest_possible_p_below_excluded_window":str(allowed_left),"smallest_possible_p_above_excluded_window":str(allowed_right),
         "min_distance_from_midpoint":min(t-allowed_left,allowed_right-t),
         "number_of_integer_rows_excluded_at_arithmetic_cut":allowed_right-allowed_left-1,
         "fraction_of_original_row_interval_excluded_log2":log2(allowed_right-allowed_left-1)-log2(u-r),
         "all_powers_through_719_lower_count_log2":[log2(v) for v in c],
         "zeta_coefficient_absolute_precision_sufficient_under_balance":"2^-989",
         "arithmetic_midpoint_side":"unresolved"}
    (ROOT/"results"/"rsa2048-bounds.json").write_text(json.dumps(out,indent=2)+"\n")
    print({lk:out[lk] for lk in ("first_geometric_decision","raw_second_log_half_sums_log2",
          "min_distance_from_midpoint","number_of_integer_rows_excluded_at_arithmetic_cut",
          "fraction_of_original_row_interval_excluded_log2","lower_bound_offset_over_floor_sqrt_log2",
          "all_powers_through_719_lower_count_log2")},flush=True)
    print([(k,v["largest_odd_prime"]) for k,v in asc.items()],flush=True)
if __name__=="__main__":main()
