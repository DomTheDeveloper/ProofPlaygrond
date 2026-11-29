"""Bound the positive Gaussian after subtracting the certified neighbor at N-1."""
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile
import mpmath as mp


ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"

def exp_upper(x):
    """Upper-bound exp(-x) using exact rationals and round upward to a dyadic."""
    term = total = Fraction(1)
    for i in range(1, 121):
        term = term*x/i
        total += term
    scale = 1 << 110
    ticks = -(-scale*total.denominator//total.numerator)
    return Fraction(ticks, scale)


def certified_bias_bound(c, offsets, radius):
    c = Fraction(c)
    near_scale = (Fraction(999, 1000)*c)**2/2
    near = Fraction(1001, 1000)*1421**2*sum(exp_upper(near_scale*k*k) for k in offsets)
    d = radius + 1
    a = c*c/8
    middle = 8*1421**2*exp_upper(a*d*d)/(1-exp_upper(a*(2*d+1)))
    return near + middle + Fraction(1, 2**200)


def main():
    mp.mp.dps = 60
    certificate = json.loads((DATA / "neighbor-primality.json").read_text())
    case = certificate["case"]
    cohort = json.loads((DATA / "holdout-products.json").read_text())
    n = int(cohort[case])
    r = int(certificate["odd_part"])
    assert certificate["offset"] == -1 and 4*r == n-1
    radius = 256
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "neighborhood"
        subprocess.run(["g++", "-O2", str(ROOT/"neighborhood.cpp"), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        run = subprocess.run([exe, str(radius)], input=str(n)+"\n", text=True, capture_output=True, check=True)
    rows = [tuple(map(int,line.split())) for line in run.stdout.splitlines()]
    unresolved = [k for k, _, zero in rows if k != -1 and not zero]
    assert len(rows) == 2*radius and min(unresolved) >= -radius and n.bit_length() == 2048
    # ln(N+H)<1421, (N/(N-H))^2<1.001 and N/(N+H)>.999 for this input.
    # Use intentionally loose rational constants to avoid 1+tiny cancellation.
    def upper(c):
        c = mp.mpf(c)
        near = mp.mpf("1.001")*1421**2*sum(mp.exp(-(mp.mpf(".999")*c*k)**2/2) for k in unresolved)
        d=radius+1
        mid=8*1421**2*mp.exp(-c**2*d*d/8)/(1-mp.exp(-c**2*(2*d+1)/8))
        # For c>=1/100 and a 2048-bit n the outer error is <2^-200.
        assert c >= mp.mpf(".01")
        return near + mid + mp.mpf(2)**-200
    eps=mp.mpf(2)**-14
    step=next(j for j in range(1,1601) if upper(mp.mpf(j)/100)<eps/2)
    c=mp.mpf(step)/100
    rigorous=certified_bias_bound(Fraction(step,100),unresolved,radius)
    rigorous_ticks=-(-(1<<64)*rigorous.numerator//rigorous.denominator)
    assert Fraction(rigorous_ticks,1<<64) < Fraction(1179,100000000) < Fraction(1,1<<14)
    coeff=2*mp.log(2)*mp.log(r)
    divisor=mp.mpf(n)*mp.log1p(1/mp.mpf(n-1))
    raw_threshold=mp.sqrt(2*(mp.log(coeff/eps)+2*mp.log1p(1/mp.mpf(n-1))))/divisor
    out={
        "case":case, "radius":radius, "small_prime_cutoff":100000,
        "zero_offsets":[k for k,d,z in rows if z], "unresolved_offsets":unresolved,
        "subtracted_offset":-1, "subtracted_coefficient":float(coeff),
        "single_term_lower_bound_tau_over_n":float(raw_threshold),
        "nearest_unresolved_distance":min(map(abs,unresolved)),
        "certified_sufficient_tau_over_n":f"{step//100}.{step%100:02d}",
        "upper_bound_remaining_bias":float(upper(c)),
        "rigorous_bias_upper_ticks":rigorous_ticks, "rigorous_bias_tick_denominator":str(1<<64),
        "coefficient_tolerance":float(eps)
    }
    (DATA/"corrected-filter.json").write_text(json.dumps(out,indent=2)+"\n")
    print(case, "zeros",len(out["zero_offsets"]), "nearest unknown",out["nearest_unresolved_distance"],
          "uncorrected necessary scale",float(raw_threshold),"corrected sufficient scale",c,"bound",float(upper(c)))


if __name__=="__main__":
    main()
