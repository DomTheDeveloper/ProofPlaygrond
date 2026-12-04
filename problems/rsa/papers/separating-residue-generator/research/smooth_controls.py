"""Replay constructed and ordinary signed controls from the published research directory."""
import argparse
import hashlib
import json
from math import gcd
from pathlib import Path
from random import Random

from flint import fmpz
from signed_projection import Torus, sample_projection, recover
from smooth_signed import checkpoint_residues, prime_power_blocks, recover_smooth

CAP = 256
BOUND = 31
FIXTURES = [(127, 60, 2006801618, 2),
            (521, 295, 29053451038, 2),
            (4253, 2463, 25315284558, 3)]


def checked_difference_count(arithmetic, point, labels, widths):
    p, q = labels
    count = 0
    for width in widths:
        marks = arithmetic.marks(point, width)
        for values in zip(*marks):
            unique = {(x % p, x % q) for x in values}
            if len(unique) != len({a for a, _ in unique}) or len(unique) != len({b for _, b in unique}):
                raise AssertionError("bounded miss concealed a separating coordinate")
            count += len(values)*(len(values)-1)//2
    return count


def certify(s, e, k, witness):
    p = fmpz(2)**s-1
    assert all(s % d for d in range(2, 1+int(s**0.5)))
    x = fmpz(4)
    for _ in range(s-2):
        x = (x*x-2) % p
    assert x == 0
    power = 3**e
    q = fmpz(k*power+1)
    assert power**2 > q
    assert pow(fmpz(witness), int(q)-1, q) == 1
    assert gcd(int(pow(fmpz(witness), (int(q)-1)//3, q))-1, q) == 1
    return int(p), int(q)


def check_hit(n, labels, got):
    if got["status"] != "factored" or sorted(got["factors"]) != sorted(labels):
        raise AssertionError("factor verification failed")
    if not (1 < min(labels) < max(labels) < n and labels[0]*labels[1] == n):
        raise AssertionError("invalid factor labels")
    witness = got.get("witness", got.get("residue"))
    if witness is not None and gcd(n, witness) not in labels:
        raise AssertionError("gcd verification failed")


def fixture_rows():
    rows = []
    for s, e, k, witness in FIXTURES:
        n = (2**s-1)*(k*3**e+1)
        seed = 23746819+n.bit_length()
        # Neither solver receives these construction parameters or any factor labels.
        result = recover_smooth(n, CAP, d=-1, seed=seed, smooth_bound=BOUND)
        plain = recover(n, D=-1, max_width=CAP, rng=Random(seed))
        p, q = certify(s, e, k, witness)
        check_hit(n, (p, q), result)
        assert plain["status"] == "bounded_miss"
        labels = sorted((p,q))
        pair, _ = sample_projection(n,-1,Random(seed))
        verified = checked_difference_count(*pair, labels, [r["width"] for r in plain["rounds"]])
        signs = [(sx, sy) for sx in (1,-1) for sy in (1,-1)]
        gcds = [gcd(p+sx,q+sy) for sx,sy in signs]
        old_parameter = min(min(p+sx,q+sy)//g for (sx,sy),g in zip(signs,gcds))
        envelope = 1
        for prime, exponent in prime_power_blocks(n.bit_length(), BOUND):
            envelope *= prime**exponent
        def reduced(sx, sy, g):
            a, b = (p+sx)//g, (q+sy)//g
            return min(a//gcd(a,envelope), b//gcd(b,envelope))
        new_parameter = min(reduced(sx,sy,g) for (sx,sy),g in zip(signs,gcds))
        assert new_parameter == 1 and gcds[0] <= 4
        rows.append(dict(N_hex=hex(n), bits=n.bit_length(), factor_bits=sorted((p.bit_length(),q.bit_length())),
                         mersenne_exponent=s, three_exponent=e, coefficient=k, pocklington_base=witness,
                         gcds_pp_pm_mp_mm=gcds, old_U_hex=hex(old_parameter), old_U_bits=old_parameter.bit_length(),
                         new_U=new_parameter, fixed_D=-1, seed=seed,
                         raw=dict(status=plain["status"], seconds=plain["seconds"], differences_checked=verified),
                         smooth=dict(source=result["source"], status=result["status"],
                                     checkpoint_gcd_hex=hex(gcd(n, result["witness"])),
                                     seconds=result["seconds"], blocks_used=result["blocks_used"],
                                     extra_squarings=result["extra_torus_squarings"],
                                     extra_products=result["extra_torus_products"], residues=result["residues"])))
    return rows


def ordinary_rows(source):
    rows=[]
    for record in json.loads(source):
        n=int(record["N"],16)
        if n.bit_length()>8192:
            continue
        seed=23746819+n.bit_length()
        result=recover_smooth(n, CAP, d=-1, seed=seed, smooth_bound=BOUND)
        labels=sorted(int(v,16) for v in record["labels"])
        assert labels[0]*labels[1]==n and gcd(*labels)==1
        row=dict(bits=n.bit_length(), rep=record["rep"], N_sha256=hashlib.sha256(hex(n).encode()).hexdigest(),
                 seed=seed, status=result["status"], seconds=result["seconds"], widths=result["widths"])
        if result["status"]=="factored":
            check_hit(n,labels,result)
            row["source"]=result["source"]
        else:
            (arith,z),_=sample_projection(n,-1,Random(seed))
            z, terms, costs=checkpoint_residues(arith,z,prime_power_blocks(n.bit_length(),BOUND))
            assert all(gcd(t,n) in (1,n) for t in terms)
            count=checked_difference_count(arith,z,labels,result['widths'])
            row.update(checkpoints_checked=len(terms), differences_checked=count, costs=costs)
        rows.append(row)
    return rows


def combination_fixture():
    # Public solvers run before any witness replay or inspection of labels.
    r = 2**89-1
    p, q = 2**31*r-1, 4*268435683*r-1
    n=p*q
    seed=23746819+n.bit_length()
    raw_result=recover(n, D=-1, max_width=CAP, rng=Random(seed))
    result=recover_smooth(n, CAP, d=-1, seed=seed, smooth_bound=BOUND)
    (arith, projected), info=sample_projection(n,-1,Random(seed))
    unsplit, checkpoints, _ = checkpoint_residues(arith,tuple(info["original_point"]),
                                                  prime_power_blocks(n.bit_length(),BOUND))
    # Lucas–Lehmer for r and independent torus-order certificates for both factors.
    v=4
    for _ in range(87):
        v=(v*v-2)%r
    assert v==0
    for m in (p,q):
        ring=Torus(m,-1)
        z=ring.quotient(2,1,pow(5,-1,m))
        assert (m+1)%r==0 and (r-1)**2>m and ring.power(z,m+1)==(1,0)
        x,y=ring.power(z,(m+1)//r)
        assert gcd(m,gcd(int(x)-1,int(y)))==1
    check_hit(n,(p,q),result)
    assert raw_result["status"]=="bounded_miss" and all(gcd(v,n)==1 for v in checkpoints)
    widths=[1<<i for i in range(CAP.bit_length())]
    return dict(N_hex=hex(n), bits=n.bit_length(), factors_hex=[hex(q),hex(p)], seed=seed,
                common_prime_mersenne_exponent=89, reduced_signed_orders=[2**29,268435683],
                signed_only_differences_checked=checked_difference_count(arith,projected,(p,q),widths),
                smooth_only_differences_checked=checked_difference_count(arith,unsplit,(p,q),widths),
                smooth_only_checkpoints_missed=len(checkpoints),
                combined_status=result["status"], combined_source=result["source"],
                combined_witness_hex=hex(result["witness"]), decoder_gcds=result["decoder_gcds"],
                combined_seconds=result["seconds"])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data-dir',type=Path, default=Path(__file__).resolve().parent)
    args=parser.parse_args()
    source=(args.data_dir/'orbit_controls.json').read_bytes()
    over=recover_smooth(77,1,d=-1,seed=0,smooth_bound=BOUND)
    check_hit(77,[7,11],over)
    assert over["global_identity"] and over["blocks_used"]>=2
    out=dict(width_cap=CAP, odd_prime_power_bound=BOUND, two_exponent="bit_length(N)", fixed_D=-1,
             seed_rule="23746819 + bit_length(N)", ordinary_input_sha256=hashlib.sha256(source).hexdigest(),
             over_annihilation_example=over, strict_composition=combination_fixture(),
             constructed=fixture_rows(), ordinary=ordinary_rows(source))
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
