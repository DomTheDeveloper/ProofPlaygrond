"""Independent, exact cross-check using a rational inequality for each next prime."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from ecpp_587 import verify_ecpp
import sys

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

def weight(p, e):
    return sum(Fraction(j+1, p**(e-j)) for j in range(e+1))

def vectors(budget):
    yield ()
    for f in range(2,budget+1):
        for rest in vectors(budget//f):
            yield (f-1,)+rest

@cache
def residues(es,m):
    if not es:
        return {1}
    e=es[0]
    values=set()
    for a in range(1,m):
        if gcd(a,m)==1:
            z=pow(a,-1,m)
            values.add(sum((e+1-j)*pow(z,j,m) for j in range(e+1))%m)
    return {v*w%m for v,w in product(values,residues(es[1:],m))}

def descendants(prev,es,c,goal,limits=()):
    # The still-missing factors must multiply to goal/c.
    req=Fraction(goal,c)
    bottom=prod(e+1 for e in es)
    if req<=bottom:
        return
    mods=[m for m in (3,5,7,11,13,17,19,23,29,31,37,41,43,47) if m<=prev]+[4,8]
    for m in mods:
        if not any((req.denominator*z-req.numerator)%m==0 for z in residues(es,m)):
            return
    t=len(es)
    # (1-1/x)^t >= 1-t/x. Thus x <= t * req/(req-bottom).
    cap=int(t*req/(req-bottom))
    lo=prev+1
    if limits:
        low,high=limits[0]
        lo=max(lo,low)
        if high is not None:
            cap=min(cap,high)
    if lo>cap:
        return
    if t==1:
        # Test the only possible root by monotonicity, without factoring c.
        hi=cap+1
        while lo<hi:
            m=(lo+hi)//2
            if weight(m,es[0])<=req:
                hi=m
            else:
                lo=m+1
        if lo<=cap and weight(lo,es[0])==req and is_prime(lo):
            yield (lo,)
        return
    for x in range(lo,cap+1):
        if is_prime(x):
            for tail in descendants(x,es[1:],c*weight(x,es[0]),goal,limits[1:]):
                yield (x,)+tail

@cache
def split_small_moment(t):
    # Decompose exactly only in this range. Other inputs use the original search.
    if t>10**12:
        return ()
    factors=[]
    d=2
    while d*d<=t:
        if t%d==0:
            factors.append(d)
            while t%d==0:
                t//=d
        d=3 if d==2 else d+2
    if t>1:
        factors.append(t)
    return tuple(factors)

@cache
def small_primes(p):
    return tuple(q for q in range(2,p) if is_prime(q))

@cache
def forbidden_small_part(p,a):
    # Prime divisors strictly below the least prime cannot divide n.
    # Their full powers in T_a(p) must therefore divide tau(n)+1.
    value=sum((j+1)*p**j for j in range(a+1))
    rest=value
    for q in range(2,p):
        while rest%q==0:
            rest//=q
    return value//rest

@cache
def pocklington_factor():
    # For each prime divisor l of q, both specified primes divide l-1.
    # Their product exceeds sqrt(q), ruling out a composite q.
    q = sum((j+1)*227**j for j in range(14))
    f, g = 4576002647, 234787945631
    assert is_prime(f) and is_prime(g) and f != g
    assert (q-1) % (f*g) == 0 and (f*g)**2 > q
    for r in (f, g):
        assert pow(2, q-1, q) == 1
        assert gcd(pow(2, (q-1)//r, q)-1, q) == 1
    return q

@cache
def certified_263_primes():
    # Complete Lucas certificates for the two prime factors of T_13(263).
    certificates = (
        (214805549993, (2, 2, 2, 11, 293, 8330963), 3),
        (3094619080181, (2, 2, 5, 23, 79, 139, 612643), 7),
        (3812570706782993, (2, 2, 2, 2, 7, 11, 3094619080181), 5),
        (1883836937069958237217,
         (2, 2, 2, 2, 2, 3, 5147, 3812570706782993), 15),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    return certificates[0][0], certificates[-1][0]

@cache
def certified_269_prime():
    # Complete Lucas certificates for T_13(269) and its large q-1 factor.
    certificates = (
        (14635092528104565487, (2, 3, 138561641, 17603588341), 3),
        (542512058959614745217387126772353,
         (2, 2, 2, 2, 2, 2, 2, 29, 257, 269, 144451,
          14635092528104565487), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    return certificates[-1][0]

@cache
def certified_269_successor_primes():
    certificates = (
        (13974006881147, (2, 13, 71, 22571, 335381), 2),
        (1596161396191, (2, 3, 5, 47, 89, 127, 100153), 12),
        (1647238560869113, (2, 2, 2, 3, 43, 1596161396191), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    small = 47137
    assert is_prime(small)
    q1, _, q2 = (q for q, _, _ in certificates)
    assert small * q1 * q2 == 2 * certified_269_prime() + 1
    return small, q1, q2

@cache
def certified_283_primes():
    certificates = (
        (33311847537949, (2, 2, 3, 7, 193147, 2053201), 2),
        (3498950330708810221,
         (2, 2, 3, 3, 5, 23, 97, 173, 50363928533), 6),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    moment = sum((j + 1) * 283**j for j in range(14))
    assert 9 * certificates[0][0] * certificates[1][0] == moment
    return certificates[0][0], certificates[1][0]

@cache
def certified_307_primes():
    factors = (57427, 96823, 424967, 102818321)
    assert all(is_prime(q) for q in factors)
    moment = sum((j + 1) * 307**j for j in range(10))
    assert prod(factors) == moment
    return factors

@cache
def certified_313_prime():
    # Complete Lucas certificates for the large factor of T_13(313).
    certificates = (
        (51284105359262441,
         (2, 2, 2, 5, 7, 23, 1032841, 7710161), 3),
        (1295309273607968370700398258494227,
         (2, 3, 685093, 6144547567, 51284105359262441), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    moment = sum((j + 1) * 313**j for j in range(14))
    assert 3 * certificates[-1][0] == moment
    return certificates[-1][0]

@cache
def certified_401_primes():
    """Complete factorization of T_25(401), with Lucas certificates."""
    small = (2777, 2498137)
    assert all(is_prime(q) for q in small)
    certificates = (
        (44854364709863143,
         (2, 3, 7, 19, 21379, 34549, 76099), 3),
        (30486691755424187,
         (2, 19, 67, 593, 15073, 1339669), 2),
        (5525347040369568803507,
         (2, 90619, 30486691755424187), 2),
        (10037566653262838460593813688652541806393,
         (2, 2, 2, 3, 61, 113, 1439, 7631124997,
          5525347040369568803507), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1
                   for r in set(factors))
        proved.add(q)
    moment = sum((j + 1) * 401**j for j in range(26))
    answer = small + (certificates[0][0], certificates[-1][0])
    assert prod(answer) == moment
    return answer

@cache
def certified_409_prime():
    """Complete Lucas certificate for T_12(409)."""
    certificates = (
        (319593384716803, (2, 3, 7, 188017, 40471693), 7),
        (3826786260314991211367,
         (2, 5986961, 319593384716803), 5),
        (285498811742277931917137438827867,
         (2, 3, 409, 30401537, 3826786260314991211367), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1
                   for r in set(factors))
        proved.add(q)
    moment = sum((j + 1) * 409**j for j in range(13))
    assert certificates[-1][0] == moment
    return certificates[-1][0]

@cache
def certified_419_chain_prime():
    """Lucas certificate for the large factor of T_4(839)."""
    q = 826629447841
    factors = (2, 2, 2, 2, 2, 3, 5, 7, 246020669)
    witness = 13
    assert prod(factors) == q - 1
    assert all(is_prime(r) for r in set(factors))
    assert pow(witness, q - 1, q) == 1
    assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
    moment = sum((j + 1) * 839**j for j in range(5))
    assert 3 * q == moment
    return q

@cache
def certified_431_primes():
    """Complete factorizations of T_21(431) and T_25(431)."""
    certificates = (
        (50901259, (2, 3, 683, 12421), 2),
        (2036050361, (2, 2, 2, 5, 50901259), 3),
        (182731447799029, (2, 2, 3, 3, 3, 3, 277, 2036050361), 10),
        (408716967719, (2, 29, 5351, 1316921), 7),
        (4636711, (2, 3, 3, 3, 5, 13, 1321), 6),
        (185468441, (2, 2, 2, 5, 4636711), 3),
        (80757992885189113465213993,
         (2, 2, 2, 3, 137, 1013, 133379, 980137, 185468441), 5),
        (2544456102028701855435052121524386993552097,
         (2, 2, 2, 2, 2, 3, 11, 73, 408716967719,
          80757992885189113465213993), 7),
        (3669599, (2, 1834799), 13),
        (66052783, (2, 3, 3, 3669599), 5),
        (61150311611, (2, 5, 43, 859, 165553), 2),
        (2523217, (2, 2, 2, 2, 3, 52567), 10),
        (7212319, (2, 3, 17, 70709), 11),
        (32008271723, (2, 7, 317, 7212319), 2),
        (12741733, (2, 2, 3, 3, 3, 117979), 5),
        (4844271667741331987201,
         (2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 13, 12373, 369319,
          12741733), 3),
        (6591642899211909277635103388839711484157169,
         (2, 2, 2, 2, 3, 3, 3, 3, 13, 2523217, 32008271723,
          4844271667741331987201), 19),
        (3617069, (2, 2, 7, 13, 19, 523), 10),
        (151916899, (2, 3, 7, 3617069), 2),
        (75879569, (2, 2, 2, 2, 17, 31, 8999), 3),
        (105679530977, (2, 2, 2, 2, 2, 41, 107, 752789), 3),
        (5547277, (2, 2, 3, 3, 7, 22013), 2),
        (155323757, (2, 2, 7, 5547277), 2),
        (2725310640323, (2, 31, 283, 155323757), 2),
        (1150081090216307, (2, 211, 2725310640323), 2),
        (89706325036871947, (2, 3, 13, 1150081090216307), 3),
        (8098937527, (2, 3, 53, 197, 129281), 5),
        (1719798921283, (2, 3, 13, 13, 3001, 565163), 3),
        (1387366555902446403685366447,
         (2, 3, 13, 1277, 8098937527, 1719798921283), 3),
        (67621321, (2, 2, 2, 3, 3, 5, 13, 14449), 7),
        (58695306629, (2, 2, 7, 31, 67621321), 2),
        (117390613259, (2, 58695306629), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1)//r, q) != 1 for r in set(factors))
        proved.add(q)
    t21 = sum((j + 1) * 431**j for j in range(22))
    t25 = sum((j + 1) * 431**j for j in range(26))
    f21 = (182731447799029,
           2544456102028701855435052121524386993552097)
    f25 = (712183, 66052783, 61150311611,
           6591642899211909277635103388839711484157169)
    chain4 = (3, 6091, 151916899)
    chain21 = (75879569, 105679530977, 89706325036871947,
               1387366555902446403685366447)
    chain433 = (58695306629, 117390613259)
    assert prod(f21) == t21 and prod(f25) == t25
    assert prod(chain4) == sum((j + 1) * 863**j for j in range(5))
    assert prod(chain21) == sum((j + 1) * 863**j for j in range(22))
    assert 3 * chain433[0] == sum((j + 1) * 433**j for j in range(5))
    assert 2 * chain433[0] + 1 == chain433[1]
    assert is_prime(f25[0])
    return f21 + f25 + chain4 + chain21 + chain433

@cache
def certified_439_factors():
    """Prove the prime divisors of the four indicated full local moments."""
    certificates = (
        (25326082891, (2, 3, 3, 3, 3, 5, 2441, 12809), 2),
        (4453357970557, (2, 2, 3, 3, 11, 389, 421, 68669), 2),
        (109672890951493, (2, 2, 3, 3, 11, 30757, 9004511), 6),
        (35264923, (2, 3, 7, 11, 37, 2063), 2),
        (994462289, (2, 2, 2, 2, 167, 372179), 3),
        (118537860234333817, (2, 2, 2, 3, 3, 19, 87133, 994462289), 5),
        (292615995962398080896076371, (2, 5, 7, 35264923, 118537860234333817), 2),
        (585231991924796161792152743, (2, 292615995962398080896076371), 5),
        (667469961894052368039509630751847, (2, 3, 433, 439, 585231991924796161792152743), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q-1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in set(factors))
        assert pow(witness, q-1, q) == 1
        assert all(gcd(pow(witness, (q-1)//r, q)-1, q) == 1 for r in set(factors))
        proved.add(q)
    factorizations = {
        4: (3, 117563, 527507),
        6: (2, 2, 495571, 25326082891),
        10: (2, 3, 4453357970557, 109672890951493),
        12: (667469961894052368039509630751847,),
    }
    for e, factors in factorizations.items():
        assert prod(factors) == sum((i+1)*439**i for i in range(e+1))
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in set(factors))
    return tuple(sorted({r for factors in factorizations.values() for r in factors}))


@cache
def certified_443_factors():
    """Prime divisors needed for the least-prime-443 layer."""
    certificates = (
        (8986283, (2, 491, 9151), 2),
        (17972567, (2, 8986283), 5),
        (143780537, (2, 2, 2, 17972567), 3),
        (43629347, (2, 2003, 10891), 2),
        (8277708747617, (2, 2, 2, 2, 2, 7, 7, 11, 11, 43629347), 3),
        (46011457, (2, 2, 2, 2, 2, 2, 3, 3, 3, 26627), 5),
        (29508421, (2, 2, 3, 5, 151, 3257), 6),
        (145830616583, (2, 7, 353, 29508421), 5),
        (12619879, (2, 3, 653, 3221), 3),
        (1728737447, (2, 17, 83, 173, 3541), 5),
        (214367249, (2, 2, 2, 2, 101, 109, 1217), 3),
        (228793984129, (2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 67, 317, 1039), 11),
        (3398084859321368641,
         (2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 191, 228793984129), 7),
        (6584407866379548231030163,
         (2, 3, 3, 3, 3, 3, 3, 3, 443, 3398084859321368641), 3),
        (40563181, (2, 2, 3, 3, 3, 3, 5, 7, 7, 7, 73), 6),
        (6350490490999, (2, 3, 97, 269, 40563181), 6),
        (534103050044875841,
         (2, 2, 2, 2, 2, 2, 5, 31183, 93739, 571001), 3),
        (55908839072597513284199,
         (2, 7, 7477, 534103050044875841), 7),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1 for r in set(factors))
        proved.add(q)
    factorizations = {
        (443, 4): (3, 18803, 3419963),
        (443, 5): (3, 5, 5, 9511, 143780537),
        (443, 6): (2, 2, 1601, 8277708747617),
        (443, 7): (2, 2, 46011457, 145830616583),
        (443, 8): (613141, 12619879, 1728737447),
        (443, 9): (6584407866379548231030163,),
        (443, 13): (6350490490999, 55908839072597513284199),
        (887, 4): (3, 4817, 214367249),
    }
    for (p, e), factors in factorizations.items():
        assert prod(factors) == sum((j + 1) * p**j for j in range(e + 1))
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in set(factors))
    return tuple(sorted({r for factors in factorizations.values() for r in factors}))


@cache
def certified_449_factors():
    """Prime divisors needed for the least-prime-449 layer."""
    certificates = (
        (32851801, (2, 2, 2, 3, 3, 5, 5, 18251), 14),
        (60478001, (2, 2, 2, 2, 5, 5, 5, 11, 2749), 6),
        (175265246899, (2, 3, 3, 7, 23, 60478001), 3),
        (1045614797939, (2, 67, 1171, 6663617), 2),
        (16134658021, (2, 2, 3, 3, 5, 13, 59, 116867), 6),
        (4808831238654555181,
         (2, 2, 3, 5, 577, 8609, 16134658021), 2),
        (7188856581307871918843714684616645809,
         (2, 2, 2, 2, 19, 4703, 1045614797939, 4808831238654555181), 3),
        (627033833, (2, 2, 2, 5503, 14243), 3),
        (78237883, (2, 3, 3, 29, 71, 2111), 2),
        (8293215599, (2, 53, 78237883), 7),
        (222468199, (2, 3, 37, 1002109), 6),
        (764402028329, (2, 2, 2, 29, 26731, 123259), 6),
        (38986695749796247573,
         (2, 2, 3, 7, 23, 26399, 764402028329), 5),
        (37870589, (2, 2, 7, 1352521), 2),
        (60971648291, (2, 5, 7, 23, 37870589), 7),
        (1790446499, (2, 419, 997, 2143), 2),
        (25066250987, (2, 7, 1790446499), 2),
        (418762595128002998021459,
         (2, 137, 60971648291, 25066250987), 2),
        (837525190256005996042919,
         (2, 418762595128002998021459), 11),
        (1263954656792831143909399093368946362119406610915119463,
         (2, 3, 29, 222468199, 38986695749796247573,
          837525190256005996042919), 3),
        (68253551466812881771107551041923103554447956989416451003,
         (2, 3, 3, 3,
          1263954656792831143909399093368946362119406610915119463), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    factorizations = {
        25: (1003019, 1270103, 32851801, 175265246899,
             7188856581307871918843714684616645809),
        28: (3, 5, 627033833, 8293215599,
             68253551466812881771107551041923103554447956989416451003),
    }
    for e, factors in factorizations.items():
        assert prod(factors) == sum((j + 1) * 449**j for j in range(e + 1))
        assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in factors)
    return tuple(sorted({r for factors in factorizations.values() for r in factors}))


@cache
def certified_461_factors():
    """Prime divisors needed for the least-prime-461 layer."""
    certificates = (
        (477647899, (2, 3, 7, 13, 874813), 3),
        (9416347663, (2, 3, 241, 6511997), 3),
        (2406573637623563, (2, 11, 11617, 9416347663), 2),
        (11852263, (2, 3, 3, 43, 15313), 5),
        (514960543, (2, 3, 3, 73, 391903), 3),
        (367681827703, (2, 3, 7, 17, 514960543), 5),
        (104588681334159405337,
         (2, 2, 2, 3, 11852263, 367681827703), 5),
        (4054484820600023507294143,
         (2, 3, 7, 13, 71, 104588681334159405337), 12),
        (21983416697293327456548843347,
         (2, 2711, 4054484820600023507294143), 2),
        (188090113262041709718231903676933,
         (2, 2, 3, 23, 31, 21983416697293327456548843347), 2),
        (1238817912977785312717190787187383817901,
         (2, 2, 5, 5, 7, 97, 97,
          188090113262041709718231903676933), 2),
        (213449622406948886201024974616126238622162775909475855225749,
         (2, 2, 7, 2557, 2406573637623563,
          1238817912977785312717190787187383817901), 2),
        (70158841, (2, 2, 2, 3, 5, 73, 8009), 31),
        (101578151, (2, 5, 5, 2031563), 17),
        (9007375573716328043,
         (2, 13, 1627, 2096221, 101578151), 2),
        (45406477, (2, 2, 3, 3, 97, 13003), 2),
        (1362194311, (2, 3, 5, 45406477), 3),
        (119873099369, (2, 2, 2, 11, 1362194311), 3),
        (958984794953, (2, 2, 2, 119873099369), 3),
        (24933604668779, (2, 13, 958984794953), 2),
        (5086455352430917, (2, 2, 3, 17, 24933604668779), 6),
        (1628381983, (2, 3, 2207, 122971), 3),
        (4878455671, (2, 3, 3, 5, 11, 4927733), 6),
        (925760739339649797305849,
         (2, 2, 2, 7, 2081, 1628381983, 4878455671), 3),
        (379561903129256416895398091,
         (2, 5, 41, 925760739339649797305849), 2),
        (1175337272633976315693605334810791115007970821343,
         (2, 304393, 5086455352430917,
          379561903129256416895398091), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    factorizations = {
        25: (477647899,
             213449622406948886201024974616126238622162775909475855225749),
        28: (3, 5, 70158841, 9007375573716328043,
             1175337272633976315693605334810791115007970821343),
    }
    for e, factors in factorizations.items():
        assert prod(factors) == sum((j + 1) * 461**j for j in range(e + 1))
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in factors)
    return tuple(sorted({r for factors in factorizations.values() for r in factors}))


@cache
def certified_467_factors():
    """Prime divisors needed for the least-prime-467 layer."""
    certificates = (
        (78249433, (2, 2, 2, 3, 373, 8741), 5),
        (782494331, (2, 5, 78249433), 2),
        (41514787, (2, 3, 3, 709, 3253), 2),
        (1909680203, (2, 23, 41514787), 5),
        (76160799733, (2, 2, 3, 37061, 171251), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    t9 = (7083499, 782494331, 1909680203)
    assert prod(t9) == sum((j + 1) * 467**j for j in range(10))
    assert all(r in proved or (r <= 10_000_000 and is_prime(r)) for r in t9)
    t57_factor = 76160799733
    assert sum((j + 1) * 467**j for j in range(58)) % t57_factor == 0
    return tuple(sorted(t9 + (t57_factor,)))


@cache
def certified_479_factors():
    """Prime divisors needed for the least-prime-479 layer."""
    certificates = (
        (37650031, (2, 3, 5, 11, 271, 421), 11),
        (79318556486132556604693560491,
         (2, 5, 19, 263, 5323, 1306139, 6063931, 37650031), 2),
        (3840380209, (2, 2, 2, 2, 3, 3, 3, 7, 401, 3167), 11),
        (2263228226288717, (2, 2, 147331, 3840380209), 2),
        (26608781, (2, 2, 5, 11, 79, 1531), 3),
        (42404471, (2, 5, 4240447), 7),
        (37655170249, (2, 2, 2, 3, 37, 42404471), 13),
        (25479149197, (2, 2, 3, 227, 9353579), 2),
        (302386542669997, (2, 2, 3, 23, 43, 25479149197), 2),
        (3407291562805526197,
         (2, 2, 3, 3, 313, 302386542669997), 5),
        (7260968101982946665652131488052126390641693,
         (2, 2, 3, 3, 3, 47, 419, 26608781, 37655170249,
          3407291562805526197), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    factorizations = {
        4: (3, 9439, 9310879),
        12: (23957, 79318556486132556604693560491),
        25: (68281, 236707, 2263228226288717,
             7260968101982946665652131488052126390641693),
    }
    for e, factors in factorizations.items():
        assert prod(factors) == sum((j + 1) * 479**j for j in range(e + 1))
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in factors)
    return tuple(sorted({r for factors in factorizations.values() for r in factors}))


@cache
def certified_487_factors():
    """Prime divisors needed for the least-prime-487 layer."""
    certificates = (
        (10985291, (2, 5, 157, 6997), 6),
        (2278303, (2, 3, 13, 29209), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    q9, q60 = (10985291, 2278303)
    assert sum((j + 1) * 487**j for j in range(10)) % q9 == 0
    assert sum((j + 1) * 487**j for j in range(61)) % q60 == 0
    return tuple(sorted((q9, q60)))


@cache
def certified_491_factors():
    """Prime divisor needed for the least-prime-491 layer."""
    q = 74505131977
    factors = (2, 2, 2, 3, 11, 71, 593, 6703)
    witness = 5
    assert prod(factors) == q - 1
    assert all(r <= 10_000_000 and is_prime(r) for r in set(factors))
    assert pow(witness, q - 1, q) == 1
    assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
               for r in set(factors))
    assert sum((j + 1) * 983**j for j in range(13)) % q == 0
    return (q,)


@cache
def certified_503_factors():
    """Prime divisors of local moments needed for the least-prime-503 layer."""
    small = (8147, 10899209, 1216541551)
    assert all(is_prime(q) for q in small)
    certificates = (
        (26065693349, (2, 2, 29, 419, 536287), 2),
        (56771080114123, (2, 3, 3, 11, 11, 26065693349), 3),
        (1248963762510707, (2, 11, 56771080114123), 2),
        (140534590487, (2, 19, 7127, 518911), 5),
        (345553861247897, (2, 2, 2, 7, 7, 307, 1783, 1610423), 3),
        (238432164261048931, (2, 3, 5, 23, 345553861247897), 2),
        (690215519345889109,
         (2, 2, 3, 11, 13, 1319, 34513, 8835679), 2),
        (1896712247162503271533,
         (2, 2, 3, 229, 690215519345889109), 2),
        (62102152396594682116533487,
         (2, 3, 3, 17, 107, 1896712247162503271533), 29),
        (266528710821412022109611567232271539726943147,
         (2, 3, 3, 238432164261048931, 62102152396594682116533487), 2),
        (674217058109673310528911325697259879233596325351568766603,
         (2, 3, 3, 140534590487,
          266528710821412022109611567232271539726943147), 2),
        (42659401646883945868279443474872264567866037127544366454869197799153118141861,
         (2, 2, 5, 17, 149, 1248963762510707,
          674217058109673310528911325697259879233596325351568766603), 7),
        (60235013, (2, 2, 17, 47, 47, 401), 2),
        (636202207307, (2, 5281, 60235013), 2),
        (1043371619983481, (2, 2, 2, 5, 41, 636202207307), 6),
        (15191381593, (2, 2, 2, 3, 3, 43, 1447, 3391), 5),
        (2055442091367457571, (2, 5, 197, 1043371619983481), 2),
        (36287411933, (2, 2, 32173, 281971), 2),
        (3701316017167, (2, 3, 17, 36287411933), 21),
        (320066105936828222533,
         (2, 2, 3, 11, 655103, 3701316017167), 14),
        (35248337, (2, 2, 2, 2, 619, 3559), 3),
        (16843662874275183209,
         (2, 2, 2, 23, 11701, 221951, 35248337), 3),
        (235811280239852564927, (2, 7, 16843662874275183209), 5),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    q28 = 42659401646883945868279443474872264567866037127544366454869197799153118141861
    successor = (31, 1167821, 15191381593, 2055442091367457571,
                 320066105936828222533, 235811280239852564927)
    assert all(is_prime(q) for q in successor[:2])
    assert prod(successor) == 2 * q28 + 1
    assert sum((j + 1) * 503**j for j in range(25)) % 8147 == 0
    assert sum((j + 1) * 503**j for j in range(22)) % 10899209 == 0
    assert sum((j + 1) * 503**j for j in range(25)) % 1216541551 == 0
    assert sum((j + 1) * 503**j for j in range(29)) == 3 * q28
    return tuple(sorted(small + (q28,) + successor))


@cache
def certified_509_factors():
    """Prime divisors needed for the least-prime-509 forced chains."""
    certificates = (
        (10836929, (2, 2, 2, 2, 2, 2, 169327), 3),
        (21673859, (2, 10836929), 2),
        (2760707698398197, (2, 2, 6011, 71039, 1616281), 2),
        (93444854619392980475433187993,
         (2, 2, 2, 3, 65071, 21673859, 2760707698398197), 5),
        (47656875855890420042470925876431,
         (2, 3, 5, 17, 93444854619392980475433187993), 15),
        (408396682273, (2, 2, 2, 2, 2, 3, 173, 3121, 7879), 5),
        (224497381922542986239249612899949,
         (2, 2, 11927, 12637, 2430469, 375149, 408396682273), 2),
        (185564932806599, (2, 281, 743, 1879, 236507), 11),
        (29922992681, (2, 2, 2, 5, 7, 7, 17, 367, 2447), 3),
        (19239037, (2, 2, 3, 17, 94309), 23),
        (76956149, (2, 2, 19239037), 2),
        (869142746807, (2, 5647, 76956149), 5),
        (49889887541663900558719332444584615929,
         (2, 2, 2, 3, 3, 5591, 65699, 72533, 29922992681,
          869142746807), 13),
        (32423297, (2, 2, 2, 2, 2, 2, 2, 253307), 3),
        (453926159, (2, 7, 32423297), 7),
        (4915000331, (2, 5, 29, 127, 133451), 10),
        (720137059, (2, 3, 109, 1101127), 2),
        (6237612169, (2, 2, 2, 3, 449, 578843), 7),
        (30104952944559148047643,
         (2, 3, 1117, 720137059, 6237612169), 2),
        (63721451, (2, 5, 5, 13, 13, 7541), 10),
        (197752903, (2, 3, 239, 239, 577), 5),
        (30033128884417,
         (2, 2, 2, 2, 2, 2, 3, 7, 113, 197752903), 10),
        (11297109169, (2, 2, 2, 2, 3, 3, 41, 1913467), 7),
        (120344677, (2, 2, 3, 41, 244603), 5),
        (43963789187, (2, 43, 67, 1201, 6353), 2),
        (2637827351221, (2, 2, 3, 5, 43963789187), 2),
        (1904690883386740803703,
         (2, 3, 120344677, 2637827351221), 3),
        (56620216386372062357735651567,
         (2, 41, 362521, 1904690883386740803703), 5),
        (13432640863, (2, 3, 19, 53, 2223211), 3),
        (253154431, (2, 3, 3, 3, 5, 103, 9103), 3),
        (3616564201267, (2, 3, 2381, 253154431), 2),
        (61613411555644724077933,
         (2, 2, 3, 7, 163, 1244263, 3616564201267), 5),
        (357536518461153958590548414946509329,
         (2, 2, 2, 2, 3, 3, 3, 13432640863,
          61613411555644724077933), 7),
        (988383107, (2, 31, 757, 21059), 2),
        (10347037367, (2, 19, 2851, 95507), 5),
        (111870677, (2, 2, 17, 1645157), 2),
        (671224063, (2, 3, 111870677), 3),
        (149011741987, (2, 3, 37, 671224063), 3),
        (138395989, (2, 2, 3, 3, 3844333), 6),
        (3603001177627, (2, 3, 4339, 138395989), 5),
        (175396211, (2, 5, 11, 389, 4099), 6),
        (6665056019, (2, 19, 175396211), 2),
        (8677902936739, (2, 3, 7, 31, 6665056019), 2),
        (22101577431521824321,
         (2, 2, 2, 2, 2, 2, 3, 5, 7, 379, 8677902936739), 13),
        (24494257, (2, 2, 2, 2, 3, 3, 170099), 5),
        (130353144994489,
         (2, 2, 2, 3, 13, 37, 461, 24494257), 11),
        (93857557, (2, 2, 3, 13, 601651), 5),
        (392019731, (2, 5, 173, 226601), 2),
        (784039463, (2, 392019731), 5),
        (25089262817, (2, 2, 2, 2, 2, 784039463), 3),
        (3010711538041, (2, 2, 2, 3, 5, 25089262817), 38),
        (366195451, (2, 3, 5, 5, 691, 3533), 2),
        (87367747323221,
         (2, 2, 5, 7, 13, 29, 41, 101, 399739), 3),
        (57580356307, (2, 3, 11, 41131, 21211), 2),
        (525016991, (2, 5, 3583, 14653), 7),
        (400601614574767, (2, 3, 11, 11, 1051, 525016991), 3),
        (18427674270439283, (2, 23, 400601614574767), 2),
        (109850683, (2, 3, 127, 144161), 2),
        (112047696661, (2, 2, 3, 5, 17, 109850683), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    factorizations = {
        (509, 4): (3, 112047696661),
        (1019, 4): (3, 2207, 2341, 348083),
        (1019, 12): (23, 14879, 47656875855890420042470925876431),
        (1019, 13): (6701, 11897, 224497381922542986239249612899949),
        (1019, 21): (446603, 7907833, 185564932806599,
                     49889887541663900558719332444584615929),
        (2039, 4): (3, 53, 1733, 4153, 75553),
        (2039, 12): (453926159, 4915000331, 30104952944559148047643),
        (2039, 13): (53, 1579, 1709, 16091, 43189, 775367,
                     63721451, 30033128884417),
        (4079, 4): (3, 40849, 11297109169),
        (4079, 12): (401, 1031, 28817, 408943,
                     56620216386372062357735651567),
        (4079, 13): (19, 601, 14009, 21187,
                     357536518461153958590548414946509329),
        (8159, 4): (3, 11, 11, 13, 4751, 988383107),
        (8159, 12): (109, 3603001177627, 22101577431521824321,
                     130353144994489),
        (16319, 4): (3, 19, 61, 9857, 10347037367),
        (32639, 4): (3, 43, 295201, 149011741987),
    }
    partial_4079_28 = (3, 5, 5653, 14153, 36061, 93857557,
                       3010711538041)
    partial_1019_28 = (3, 5, 239, 3943, 346607, 366195451,
                       57580356307)
    partial_2039_28 = (3, 5, 87367747323221, 18427674270439283)
    for (q, e), factors in factorizations.items():
        moment = sum((j + 1) * q**j for j in range(e + 1))
        assert prod(factors) == moment
        assert all(r in proved or is_prime(r) for r in set(factors))
    moment = sum((j + 1) * 4079**j for j in range(29))
    assert moment % prod(partial_4079_28) == 0
    assert all(r in proved or is_prime(r) for r in set(partial_4079_28))
    moment = sum((j + 1) * 1019**j for j in range(29))
    assert moment % prod(partial_1019_28) == 0
    assert all(r in proved or is_prime(r) for r in set(partial_1019_28))
    moment = sum((j + 1) * 2039**j for j in range(29))
    assert moment % prod(partial_2039_28) == 0
    assert all(r in proved or is_prime(r) for r in set(partial_2039_28))
    return tuple(sorted({r for fs in factorizations.values() for r in fs} |
                        set(partial_4079_28) | set(partial_1019_28) |
                        set(partial_2039_28)))


@cache
def certified_523_factors():
    """Prime divisors needed for the least-prime-523 forced chain."""
    certificates = (
        (34342883, (2, 7, 37, 167, 397), 2),
        (507000397, (2, 2, 3, 7, 6035719), 2),
        (2028001589, (2, 2, 507000397), 2),
        (23264769079, (2, 3, 3, 3, 503, 856519), 3),
        (232647690791, (2, 5, 23264769079), 17),
        (103918988891, (2, 5, 29, 547, 655103), 2),
        (2689444028197928641384331,
         (2, 5, 41, 821, 34342883, 232647690791), 6),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    large = (2028001589, 2689444028197928641384331)
    successor_one = (593, 6839803)
    successor_two = (31, 37, 7349, 6140531, 103918988891)
    moment = sum((j + 1) * 523**j for j in range(13))
    assert moment == prod(large)
    assert 2 * large[0] + 1 == prod(successor_one)
    assert 2 * large[1] + 1 == prod(successor_two)
    assert all(q in proved or is_prime(q)
               for q in set(large + successor_one + successor_two))
    return tuple(sorted(set(large + successor_one + successor_two)))


@cache
def certified_547_factors():
    """Prime divisors needed for the least-prime-547 forced chains."""
    certificates = (
        (23978780431, (2, 3, 5, 11, 1747, 41593), 11),
        (5370245393, (2, 2, 2, 2, 263, 307, 4157), 3),
        (107727122583581, (2, 2, 5, 17, 59, 5370245393), 2),
        (1393354351, (2, 3, 3, 5, 5, 1453, 2131), 3),
        (38541389, (2, 2, 53, 137, 1327), 2),
        (652659881327, (2, 8467, 38541389), 5),
        (1729809749469080801,
         (2, 2, 2, 2, 2, 5, 5, 3313, 652659881327), 3),
        (15985853621, (2, 2, 5, 11, 1747, 41593), 2),
        (6552346121, (2, 2, 2, 5, 41, 97, 41189), 6),
        (13104692243, (2, 6552346121), 2),
        (928902901, (2, 2, 3, 5, 5, 1453, 2131), 2),
        (6224595469, (2, 2, 3, 7, 13, 5700179), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    t9 = (17, 23978780431, 107727122583581)
    t13 = (3, 7, 23, 4728181, 1393354351, 1729809749469080801)
    successors = (3, 7, 11, 31, 41, 223, 401, 523, 7309,
                  15985853621, 13104692243, 928902901, 6224595469)
    moment9 = sum((j + 1) * 547**j for j in range(10))
    moment13 = sum((j + 1) * 547**j for j in range(14))
    assert moment9 == prod(t9)
    assert moment13 == prod(t13)
    assert 2 * 23978780431 + 1 == 3 * 15985853621
    assert 2 * 107727122583581 + 1 == 41 * 401 * 13104692243
    assert 2 * 4728181 + 1 == 3 * 3 * 7 * 7 * 41 * 523
    assert 2 * 1393354351 + 1 == 3 * 928902901
    assert (2 * 1729809749469080801 + 1 ==
            11 * 31 * 223 * 7309 * 6224595469)
    assert all(q in proved or is_prime(q)
               for q in set(t9 + t13 + successors))
    return tuple(sorted(set(t9 + t13 + successors)))


def _jacobi(a, n):
    a %= n
    ans = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                ans = -ans
        a, n = n, a
        if a % 4 == n % 4 == 3:
            ans = -ans
        a %= n
    return ans if n == 1 else 0


def _matmul2(a, b, modulus):
    return ((a[0]*b[0] + a[1]*b[2]) % modulus,
            (a[0]*b[1] + a[1]*b[3]) % modulus,
            (a[2]*b[0] + a[3]*b[2]) % modulus,
            (a[2]*b[1] + a[3]*b[3]) % modulus)


def _lucas_u(index, p, q, modulus):
    if index == 0:
        return 0
    result = (1, 0, 0, 1)
    base = (p % modulus, (-q) % modulus, 1, 0)
    exponent = index - 1
    while exponent:
        if exponent & 1:
            result = _matmul2(result, base, modulus)
        base = _matmul2(base, base, modulus)
        exponent //= 2
    return result[0]


@cache
def certified_557_factors():
    """Independent gcd-form Lucas certificates for the p=557 layer."""
    certificates = (
        (10794083, (2, 13, 17, 24421), 2),
        (239723414648741, (2, 2, 5, 11, 29, 59, 59, 10794083), 2),
        (26629171, (2, 3, 5, 23, 38593), 3),
        (5260752506077, (2, 2, 3, 101, 163, 26629171), 2),
        (999542976154631, (2, 5, 19, 5260752506077), 29),
        (146595611, (2, 5, 7, 157, 13339), 2),
        (21942579359, (2, 7, 7, 83, 2697637), 7),
        (37665699571, (2, 3, 3, 3, 5, 149, 936259), 10),
        (10713596782868836397,
         (2, 2, 29, 167, 14683, 37665699571), 2),
        (1516340097310772305818210989387586236333,
         (2, 2, 11, 146595611, 21942579359,
          10713596782868836397), 2),
        (143955907, (2, 3, 101, 139, 1709), 2),
        (160654792213, (2, 2, 3, 3, 31, 143955907), 5),
        (380907011, (2, 5, 11, 3462791), 6),
        (132555639829, (2, 2, 3, 29, 380907011), 2),
        (1219246775147143, (2, 3, 3, 7, 73, 132555639829), 3),
        (42394295929, (2, 2, 2, 3, 53, 1093, 30493), 11),
        (18766987, (2, 3, 7, 73, 6121), 2),
        (15645941, (2, 2, 5, 782297), 3),
        (51951569, (2, 2, 2, 2, 43, 75511), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)

    huge = 9312304158704552410728341941717457119840870664004687487146354658536155089
    plus_factors = (2, 5, 11, 233, 239723414648741,
                    999542976154631,
                    1516340097310772305818210989387586236333)
    assert prod(plus_factors) == huge + 1
    assert all(r in proved or (r <= 10_000_000 and is_prime(r))
               for r in set(plus_factors))
    assert _jacobi(-43, huge) == -1
    assert _lucas_u(huge + 1, 1, 11, huge) == 0
    assert all(gcd(_lucas_u((huge + 1) // r, 1, 11, huge), huge) == 1
               for r in set(plus_factors))

    t4 = (3, 160654792213)
    t9 = (42394295929, 1219246775147143)
    t28 = (3, 79601, huge)
    successors = (3, 13, 17, 439, 3622051, 15645941,
                  18766987, 51951569)
    moment4 = sum((j + 1) * 557**j for j in range(5))
    moment9 = sum((j + 1) * 557**j for j in range(10))
    moment28 = sum((j + 1) * 557**j for j in range(29))
    assert moment4 == prod(t4)
    assert moment9 == prod(t9)
    assert moment28 == prod(t28)
    assert 2 * 160654792213 + 1 == 3 * 13 * 439 * 18766987
    assert 2 * 42394295929 + 1 == 3**4 * 17**2 * 3622051
    assert 2 * 1219246775147143 + 1 == 3 * 15645941 * 51951569
    assert all(q in proved or q == huge or is_prime(q)
               for q in set(t4 + t9 + t28 + successors))
    return tuple(sorted(set(t4 + t9 + t28 + successors)))


@cache
def certified_563_factors():
    """Independent gcd-form Lucas certificates for the p=563 layer."""
    certificates = (
        (167687167009, (2, 2, 2, 2, 2, 3, 47, 89, 417581), 7),
        (18350653, (2, 2, 3, 59, 25919), 2),
        (32610841, (2, 2, 2, 3, 5, 19, 14303), 22),
        (63433604086292339, (2, 53, 18350653, 32610841), 2),
        (9850812931, (2, 3, 3, 5, 7, 41, 381371), 2),
        (118209755173, (2, 2, 3, 9850812931), 2),
        (208179199835170301,
         (2, 2, 5, 5, 11, 1601, 118209755173), 3),
        (98508285553,
         (2, 2, 2, 2, 3, 19, 37, 151, 19333), 5),
        (413734799322601,
         (2, 2, 2, 3, 5, 5, 7, 98508285553), 17),
        (25458613859141,
         (2, 2, 5, 7, 11, 113, 8803, 16619), 2),
        (18992125938919187, (2, 373, 25458613859141), 2),
        (116831499221, (2, 2, 5, 15889, 367649), 2),
        (2307885233, (2, 2, 2, 2, 647, 222941), 3),
        (275823199548401,
         (2, 2, 2, 2, 5, 5, 7, 98508285553), 3),
        (1012913383409, (2, 2, 2, 2, 164531, 384773), 3),
        (50645669170451, (2, 5, 5, 1012913383409), 2),
        (303874015022707, (2, 3, 50645669170451), 3),
        (10074923711, (2, 5, 89, 179, 63241), 13),
        (894784360743822377,
         (2, 2, 2, 31, 157, 2281, 10074923711), 3),
        (48621191, (2, 5, 17, 19, 15053), 11),
        (1014919668469951,
         (2, 3, 5, 5, 223, 74219, 408809), 15),
        (104516105260607762172415639,
         (2, 3, 353, 48621191, 1014919668469951), 3),
        (215338890507830948627271247366058246150659483337584900331,
         (2, 5, 397, 563, 1030201, 894784360743822377,
          104516105260607762172415639), 2),
        (11120653, (2, 2, 3, 3, 3, 3, 3, 17, 673), 2),
        (19794762341, (2, 2, 5, 89, 11120653), 2),
        (11950013, (2, 2, 19, 97, 1621), 2),
        (23900027, (2, 11950013), 2),
        (74980117, (2, 2, 3, 3, 211, 9871), 14),
        (37813453, (2, 2, 3, 349, 9029), 2),
        (378134531, (2, 5, 37813453), 2),
        (42460987, (2, 3, 197, 35923), 22),
        (13417671893, (2, 2, 79, 42460987), 2),
        (8479998243019482820514808384553046533104457,
         (2, 2, 2, 3, 89, 257, 1699, 23900027, 74980117,
          378134531, 13417671893), 7),
        (37360144147, (2, 3, 13, 17, 167, 168713), 5),
        (9459105004758501746083,
         (2, 3, 3, 11, 13, 37, 41, 25031, 47087, 2055307), 2),
        (4748470712388767876533667,
         (2, 251, 9459105004758501746083), 2),
        (17587588137888690496949543428016203,
         (2, 3, 347, 1778983, 4748470712388767876533667), 2),
        (6437358313,
         (2, 2, 2, 3, 7, 11, 17, 23, 59, 151), 15),
        (3546939353, (2, 2, 2, 11, 53, 109, 6977), 3),
        (2703800599, (2, 3, 17, 89, 297841), 6),
        (81714744785623422133,
         (2, 2, 3, 3, 11, 29, 809, 3253, 2703800599), 5),
        (579674488000958529204137799899,
         (2, 3546939353, 81714744785623422133), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)

    t4 = (3, 167687167009)
    t12 = (63433604086292339, 208179199835170301)
    t13 = (11, 17, 5449, 413734799322601, 18992125938919187)
    t20 = (215338890507830948627271247366058246150659483337584900331,)
    t21 = (756641, 19794762341,
           8479998243019482820514808384553046533104457)
    successors = (3, 5, 7, 17, 23, 31, 53, 83, 373, 787, 1523,
                  310511, 893381, 2307885233, 116831499221,
                  275823199548401, 303874015022707, 41, 101, 757, 863,
                  2437, 311653, 1275559, 6437358313, 37360144147,
                  17587588137888690496949543428016203,
                  579674488000958529204137799899)
    moment4 = sum((j + 1) * 563**j for j in range(5))
    moment12 = sum((j + 1) * 563**j for j in range(13))
    moment13 = sum((j + 1) * 563**j for j in range(14))
    moment20 = sum((j + 1) * 563**j for j in range(21))
    moment21 = sum((j + 1) * 563**j for j in range(22))
    assert moment4 == prod(t4)
    assert moment12 == prod(t12)
    assert moment13 == prod(t13)
    assert moment20 == prod(t20)
    assert moment21 == prod(t21)
    assert 2 * 167687167009 + 1 == 3**2 * 53 * 787 * 893381
    assert 2 * 63433604086292339 + 1 == 23 * 31 * 1523 * 116831499221
    assert 2 * 208179199835170301 + 1 == 7 * 83 * 310511 * 2307885233
    assert 2 * 413734799322601 + 1 == 3 * 275823199548401
    assert 2 * 18992125938919187 + 1 == 5**3 * 303874015022707
    assert (2 * t20[0] + 1 ==
            863 * 2437 * 311653 * 37360144147 *
            17587588137888690496949543428016203)
    assert 2 * 19794762341 + 1 == 41 * 757 * 1275559
    assert (2 * t21[-1] + 1 ==
            3**2 * 5 * 101 * 6437358313 *
            579674488000958529204137799899)
    assert all(q in proved or is_prime(q)
               for q in set(t4 + t12 + t13 + t20 + t21 + successors))
    return tuple(sorted(set(t4 + t12 + t13 + t20 + t21 + successors)))


@cache
def certified_569_factors():
    """Independent gcd-form Lucas certificates for the p=569 layer."""
    certificates = (
        (15904356911, (2, 5, 13, 1319, 92753), 7),
        (207472129, (2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 293, 461), 11),
        (2131778605711, (2, 3, 5, 13, 13, 13, 67, 482743), 6),
        (9730262209437280031819, (2, 11, 207472129, 2131778605711), 2),
        (14996698493686494202853496055988827,
         (2, 3, 569, 19213, 23497, 9730262209437280031819), 2),
        (12092447, (2, 6046223), 5),
        (6384812017, (2, 2, 2, 2, 3, 11, 12092447), 5),
        (19235249183789, (2, 2, 11, 887, 6581, 74891), 2),
        (9353214464509, (2, 2, 3, 3, 373, 20639, 33749), 2),
        (1439291287154001687669156809,
         (2, 2, 2, 9353214464509, 19235249183789), 3),
        (117927107, (2, 11, 563, 9521), 2),
        (27622669, (2, 2, 3, 2301889), 6),
        (340597507, (2, 3, 37, 1534223), 3),
        (25181096873, (2, 2, 2, 19, 43, 3852677), 5),
        (5410460836326527, (2, 53, 2027, 25181096873), 5),
        (54583920011, (2, 5, 30577, 178513), 2),
        (1091678400221, (2, 2, 5, 54583920011), 2),
        (3000493480971732892614440933237,
         (2, 2, 127, 1091678400221, 5410460836326527), 2),
        (42922345174326414749163846350489576886679,
         (2, 3, 7, 340597507, 3000493480971732892614440933237), 3),
        (18397403, (2, 229, 40169), 2),
        (205241427869, (2, 2, 2789, 18397403), 2),
        (8329489799406242658671481085361806176168761107447253406306383,
         (2, 283, 1670527, 205241427869,
          42922345174326414749163846350489576886679), 5),
        (338221627311776305116418583588243578352304103030300706228239883388453691,
         (2, 3, 5, 7, 7, 27622669,
          8329489799406242658671481085361806176168761107447253406306383), 2),
        (2074180819, (2, 3, 1193, 289771), 2),
        (282439315214152624301023399905904521304418572169716822557020128301797530481188219612157819843,
         (2, 3, 569, 117927107, 2074180819,
          338221627311776305116418583588243578352304103030300706228239883388453691), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    t4 = (3, 11, 15904356911)
    t12 = (14996698493686494202853496055988827,)
    t13 = (6384812017, 1439291287154001687669156809)
    t33 = (282439315214152624301023399905904521304418572169716822557020128301797530481188219612157819843,)
    successors = (49477, 642899)
    moment4 = sum((j + 1) * 569**j for j in range(5))
    moment12 = sum((j + 1) * 569**j for j in range(13))
    moment13 = sum((j + 1) * 569**j for j in range(14))
    moment33 = sum((j + 1) * 569**j for j in range(34))
    assert moment4 == prod(t4)
    assert moment12 == prod(t12)
    assert moment13 == prod(t13)
    assert moment33 == prod(t33)
    assert 2 * 15904356911 + 1 == prod(successors)
    assert all(q in proved or is_prime(q)
               for q in set(t4 + t12 + t13 + t33 + successors))
    return tuple(sorted(set(t4 + t12 + t13 + t33 + successors)))


@cache
def certified_571_factors():
    """Independent gcd-form certificates for the p=571 moment divisors."""
    certificates = (
        (11569171, (2, 3, 5, 385639), 2),
        (5044158557, (2, 2, 109, 11569171), 2),
        (9479483053, (2, 2, 3, 13, 1117, 54401), 2),
        (7746130781, (2, 2, 5, 109, 3553271), 3),
        (327119102881631, (2, 5, 41, 103, 7746130781), 7),
        (2326898243, (2, 131, 8881291), 2),
        (40090577831, (2, 5, 83, 419, 115279), 13),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    t12 = (5044158557, 9479483053, 327119102881631)
    t60_small = (1317397, 527179, 527273, 2326898243, 40090577831)
    t60_cofactor = 4474196760447555292741470972699264376723850740100584249093867375916605943237224378673518812265283011203754661879129669076489056573
    moment12 = sum((j + 1) * 571**j for j in range(13))
    moment60 = sum((j + 1) * 571**j for j in range(61))
    assert moment12 == prod(t12)
    assert moment60 == prod(t60_small) * t60_cofactor
    assert all(q in proved or is_prime(q) for q in set(t12 + t60_small))
    return tuple(sorted(set(t12 + t60_small)))


@cache
def certified_577_factors():
    """Independent check of the p=577, exponent-69 moment divisor."""
    q = 240631
    cofactor = 9674312910145840462832651989362509745074796892857468463026878169648679865132019759486986846814848013432615364573759156654848795055021801468079242985706447540476504938877039842153014551347
    moment69 = sum((j + 1) * 577**j for j in range(70))
    assert is_prime(q)
    assert moment69 == q * cofactor
    return (q,)


@cache
def certified_587_factors():
    """Independent gcd-form certificates for the p=587 moment divisors."""
    certificates = (
        (98364135917, (2, 2, 191, 283, 454943), 2),
        (1488737, (2, 2, 2, 2, 2, 46523), 3),
        (2762951, (2, 5, 5, 55259), 7),
        (3915311311, (2, 3, 3, 3, 5, 17, 17, 50177), 3),
        (4597, (2, 2, 3, 383), 5),
        (555437471, (2, 5, 7, 7934821), 7),
    )
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r <= 10_000_000 and is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
    t24_cofactor = 713063976798816630054881014153759411849535184016758186017
    t33_cofactor = 49011442097219122421636620510338428704094383189980524647287433771754959
    t57_cofactor = 1477126852695989526932173785895854923067639154745159574410498216425807510040389402684590183712950057513308493129998308446767212256123035982521614737
    t72_cofactor = 321385647782004715581544169010738204914883288630660333302141351152572875172160918548594305191065860952002059007239604346302916961527195371891500797731935839683980753574940177730607921427644179622606369
    moment24 = sum((j + 1) * 587**j for j in range(25))
    moment33 = sum((j + 1) * 587**j for j in range(34))
    moment57 = sum((j + 1) * 587**j for j in range(58))
    moment72 = sum((j + 1) * 587**j for j in range(73))
    assert moment24 == certificates[0][0] * t24_cofactor
    assert moment33 == prod(q for q, _, _ in certificates[1:4]) * t33_cofactor
    assert moment57 == prod(q for q, _, _ in certificates[4:]) * t57_cofactor
    assert moment72 == 5 * t72_cofactor
    assert verify_ecpp() == t72_cofactor
    return tuple(q for q, _, _ in certificates) + (t72_cofactor,)

@cache
def certified_593_factors():
    """Independent checks of the p=593 forced moment divisors."""
    data = (
        (593, 8, 8737),
        (593, 9, 6343),
        (593, 12, 600833),
        (593, 28, 14627),
        (593, 33, 798737),
        (593, 37, 5647),
        (1187, 4, 8467),
        (1187, 13, 16741),
        (1187, 25, 585771093493),
        (1187, 28, 8020577),
    )
    for base_prime, exponent, q in data:
        moment = sum((j + 1) * base_prime**j for j in range(exponent + 1))
        assert is_prime(q)
        assert moment % q == 0
    return tuple(q for _, _, q in data)

@cache
def certified_593_exceptional_shape():
    """Independently exclude (148,1,1) with a segmented prime sieve."""
    p, exponent, target = 593, 148, 597
    numerator = sum((j + 1) * p**j for j in range(exponent + 1))
    denominator = p**exponent
    delta = target * denominator - 4 * numerator
    lower = max(p + 1, 2 * numerator // delta + 1)
    disc = 16 * numerator * numerator + 4 * delta * numerator
    upper = (4 * numerator + isqrt(disc)) // (2 * delta)
    assert (lower, upper) == (26153376, 52306751)

    base_primes = [q for q in range(2, isqrt(upper) + 1) if is_prime(q)]
    count = 0
    block_size = 1_000_000
    for block_lower in range(lower, upper + 1, block_size):
        block_upper = min(upper, block_lower + block_size - 1)
        sieve = bytearray(b'\x01') * (block_upper - block_lower + 1)
        for q in base_primes:
            first = max(q * q, ((block_lower + q - 1) // q) * q)
            if first <= block_upper:
                sieve[first - block_lower::q] = b'\x00' * (((block_upper - first) // q) + 1)
        for offset, flag in enumerate(sieve):
            if not flag:
                continue
            x = block_lower + offset
            count += 1
            y, remainder = divmod(
                numerator * (2 * x + 1), delta * x - 2 * numerator)
            assert remainder != 0 or y <= x
    assert count == 1497507
    return True

@cache
def certified_599_factors():
    """Independent gcd-form Lucas certificates for the p=599 divisors."""
    certificates = (
        (5173513034761,
         (2, 2, 2, 3, 3, 3, 5, 7, 25033, 27337), 23),
        (3995094219353,
         (2, 2, 2, 19, 72817, 360953), 3),
        (216957586676184019,
         (2, 3, 3, 7, 431, 3995094219353), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 1_000_000 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    q13 = certificates[0][0]
    q72 = certificates[-1][0]
    moment13 = sum((j + 1) * 599**j for j in range(14))
    moment72 = sum((j + 1) * 599**j for j in range(73))
    assert moment13 % q13 == 0
    assert moment72 % q72 == 0
    return q13, q72

@cache
def certified_599_exceptional_shape():
    """Independently exclude the p=599 shape (72,1,1,1)."""
    p, exponent, target = 599, 72, 585
    q = certified_599_factors()[1]
    moment = sum((j + 1) * p**j for j in range(exponent + 1))
    assert moment % q == 0
    numerator = moment * (2 * q + 1)
    denominator = p**exponent * q
    delta = target * denominator - 4 * numerator
    lower = max(p + 1, 2 * numerator // delta + 1)
    disc = 16 * numerator * numerator + 4 * delta * numerator
    upper = (4 * numerator + isqrt(disc)) // (2 * delta)
    assert (lower, upper) == (7946, 15890)
    assert upper < q
    candidates = [x for x in range(lower, upper + 1) if is_prime(x)]
    assert len(candidates) == 849
    for x in candidates:
        y, remainder = divmod(
            numerator * (2 * x + 1), delta * x - 2 * numerator)
        assert remainder or y <= x or not is_prime(y)
    return True


@cache
def certified_601_factors():
    """Independent gcd-form Lucas certificates for the p=601 divisors."""
    certificates = (
        (63149845357482823036703,
         (2, 11, 16322560399, 175857674659), 5),
        (4130536988696710470936799258502413,
         (2, 2, 3, 7, 43, 18108667, 63149845357482823036703), 2),
        (276218654527,
         (2, 3, 3, 3, 3, 3, 2731, 208111), 3),
        (1781057884390097,
         (2, 2, 2, 2, 13, 31, 276218654527), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10**12 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    q12 = certificates[1][0]
    q72 = certificates[-1][0]
    moment12 = sum((j + 1) * 601**j for j in range(13))
    moment72 = sum((j + 1) * 601**j for j in range(73))
    assert moment12 % q12 == 0
    assert moment72 % q72 == 0
    return q12, q72


@cache
def certified_601_exceptional_shapes():
    """Independently exclude the two exceptional p=601 shapes."""
    p = 601
    q12, q72 = certified_601_factors()

    moment12 = sum((j + 1) * p**j for j in range(13))
    moment24 = sum((j + 1) * q12**j for j in range(25))
    numerator = moment12 * moment24
    denominator = p**12 * q12**24
    final_denominator = 651 * denominator - 2 * numerator
    candidate, remainder = divmod(numerator, final_denominator)
    assert candidate < q12 and remainder != 0
    numerator = moment12 * (2 * q12 + 1)
    denominator = p**12 * q12
    next_moment24 = sum((j + 1) * (q12 + 1)**j for j in range(25))
    assert numerator * next_moment24 < 651 * denominator * (q12 + 1)**24

    moment72 = sum((j + 1) * p**j for j in range(73))
    numerator = moment72 * (2 * q72 + 1)
    denominator = p**72 * q72
    delta = 585 * denominator - 4 * numerator
    lower = max(p + 1, 2 * numerator // delta + 1)
    disc = 16 * numerator * numerator + 4 * delta * numerator
    upper = (4 * numerator + isqrt(disc)) // (2 * delta)
    assert (lower, upper) == (7308, 14616)
    assert upper < q72
    candidates = [x for x in range(lower, upper + 1) if is_prime(x)]
    assert len(candidates) == 779
    for x in candidates:
        y, remainder = divmod(
            numerator * (2 * x + 1), delta * x - 2 * numerator)
        assert remainder or y <= x or not is_prime(y)
    return True


@cache
def certified_617_factors():
    """Independent gcd-form Lucas certificates for T_28(617)."""
    small = (2731, 506507, 10922267)
    assert all(is_prime(q) for q in small)
    certificates = (
        (91372412933, (2, 2, 142159, 160687), 2),
        (150253518034577022433,
         (2, 2, 2, 2, 2, 3, 173, 99013, 91372412933), 10),
        (162392515357, (2, 2, 3, 89, 152052917), 5),
        (39195582643997112006449,
         (2, 2, 2, 2, 1187, 284648269, 7250331701), 3),
        (34497593308141306003685564214098486720191,
         (2, 3, 5, 13, 13, 1069, 162392515357,
          39195582643997112006449), 3),
        (5726600489151456796611803659540348795551707,
         (2, 83, 34497593308141306003685564214098486720191), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10**12 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)
    answer = small + (certificates[1][0], certificates[-1][0])
    moment = sum((j + 1) * 617**j for j in range(29))
    assert 3 * prod(answer) == moment
    return answer


@cache
def certified_619_factors():
    """Independent gcd-form certificates for the p=619 forced factors."""
    certificates = (
        (12743468224395373,
         (2, 2, 3, 3, 3, 3, 144593, 272016571), 2),
        (32037079116129967723,
         (2, 3, 419, 12743468224395373), 2),
        (946944479586043,
         (2, 3, 3, 3, 3, 3, 7, 37, 7522955333), 5),
        (2239699825894194698999,
         (2, 1182593, 946944479586043), 17),
        (201798136827869910916421490384473,
         (2, 2, 2, 787361638433, 32037079116129967723), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10**12 and is_prime(r))
                   for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
        proved.add(q)

    q = 18665400268389674375413924228984726546034085789854466240731438578086330456976218714724202413129393597
    known = (2, 2, 3, 29, 601, 4657,
             2239699825894194698999,
             201798136827869910916421490384473)
    remainder = 42400442136707112033105467886857193343
    assert prod(known) * remainder == q - 1
    assert prod(known) ** 2 > q
    assert all(r in proved or (r <= 10**12 and is_prime(r))
               for r in set(known))
    assert pow(5, q - 1, q) == 1
    assert all(gcd(pow(5, (q - 1) // r, q) - 1, q) == 1
               for r in set(known))
    assert is_prime(13331)
    moment = sum((j + 1) * 619**j for j in range(38))
    assert 3 * 13331 * q == moment
    return 13331, q


@cache
def certified_653_factors():
    """Independent complete factorization of T_13(653)."""
    certificates = (
        (178007475589564740310987,
         (2, 3, 17, 47, 131, 64499, 3414403, 1287067), 2),
        (211116866049223782008830583,
         (2, 593, 178007475589564740310987), 5),
        (8019485273745814583387438525839,
         (2, 3, 13, 487, 211116866049223782008830583), 3),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10**12 and is_prime(r)) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1 for r in set(factors))
        proved.add(q)
    answer = (6862319, certificates[-1][0])
    assert prod(answer) == sum((j + 1) * 653**j for j in range(14))
    assert is_prime(answer[0])
    return answer


@cache
def certified_653_exp8_factors():
    """Independent complete factorization of T_8(653)."""
    certificates = (
        (37452393791, (2, 5, 7, 683, 783359), 7),
        (74904787583, (2, 37452393791), 5),
        (1498095751661, (2, 2, 5, 74904787583), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or (r <= 10**12 and is_prime(r)) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1 for r in set(factors))
        proved.add(q)
    answer = (542831, 366383, certificates[-1][0])
    assert prod(answer) == sum((j + 1) * 653**j for j in range(9))
    assert all(is_prime(q) for q in answer[:2])
    return answer


@cache
def certified_653_exp33_factors():
    """Independent gcd-form Lucas certificates for two T_33(653) divisors."""
    certificates = (
        (87500087923, (2, 3, 13, 1121795999), 2),
        (650386329596897, (2, 2, 2, 2, 2, 211, 827, 4231, 27529), 3),
    )
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
                   for r in set(factors))
    answer = tuple(q for q, _, _ in certificates)
    moment = sum((j + 1) * 653**j for j in range(34))
    assert moment % prod(answer) == 0
    return answer


@cache
def certified_653_exp81_factor():
    """Independent gcd-form Lucas certificate for a T_81(653) divisor."""
    q = 160366994507
    factors = (2, 17, 23, 107, 199, 9631)
    witness = 2
    assert prod(factors) == q - 1
    assert all(is_prime(r) for r in set(factors))
    assert pow(witness, q - 1, q) == 1
    assert all(gcd(pow(witness, (q - 1) // r, q) - 1, q) == 1
               for r in set(factors))
    moment = sum((j + 1) * 653**j for j in range(82))
    assert moment % q == 0
    return q


@cache
def certified_653_exp1_chain_factor():
    """Lucas-certified prime divisor of T_9(1307)."""
    certificates = (
        (139591, (2, 3, 3, 3, 5, 11, 47), 3),
        (2887579427, (2, 10343, 139591), 2),
        (8628087327877, (2, 2, 3, 3, 83, 2887579427), 2),
    )
    proved = set()
    for q, factors, witness in certificates:
        assert prod(factors) == q - 1
        assert all(r in proved or is_prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1) // r, q) != 1
                   for r in set(factors))
        proved.add(q)
    q = certificates[-1][0]
    assert sum((j+1)*1307**j for j in range(10)) % q == 0
    return q


@cache
def certified_619_exceptional_shape():
    """Independently exclude (37,1,1,1,1) by exact rationals."""
    p = 619
    r, q = certified_619_factors()
    moment = sum((j + 1) * p**j for j in range(38))
    numerator = moment * (2 * r + 1) * (2 * q + 1)
    denominator = p**37 * r * q
    delta = 609 * denominator - 4 * numerator
    assert delta > 0
    lower = 2 * numerator // delta + 1
    discriminant = 16 * numerator * numerator + 4 * delta * numerator
    upper = (4 * numerator + isqrt(discriminant)) // (2 * delta)
    assert (lower, upper) == (15799, 31597)
    assert r < lower <= upper < q
    candidates = [x for x in range(lower, upper + 1) if is_prime(x)]
    assert len(candidates) == 1556
    for x in candidates:
        y, remainder = divmod(
            numerator * (2 * x + 1), delta * x - 2 * numerator)
        assert remainder or y <= x or not is_prime(y)
    return True


@cache
def known_prime_divisors(t):
    # Only return divisors proved prime. A large unfactored remainder
    # weakens this shortcut and still goes through the exhaustive bounds.
    if t<=10**12:
        return split_small_moment(t)
    large = pocklington_factor()
    factors = [large] if t % large == 0 else []
    factors.extend(q for q in certified_439_factors() if t % q == 0)
    factors.extend(q for q in certified_443_factors() if t % q == 0)
    factors.extend(q for q in certified_449_factors() if t % q == 0)
    factors.extend(q for q in certified_461_factors() if t % q == 0)
    factors.extend(q for q in certified_467_factors() if t % q == 0)
    factors.extend(q for q in certified_479_factors() if t % q == 0)
    factors.extend(q for q in certified_487_factors() if t % q == 0)
    factors.extend(q for q in certified_491_factors() if t % q == 0)
    factors.extend(q for q in certified_503_factors() if t % q == 0)
    factors.extend(q for q in certified_509_factors() if t % q == 0)
    factors.extend(q for q in certified_523_factors() if t % q == 0)
    factors.extend(q for q in certified_547_factors() if t % q == 0)
    factors.extend(q for q in certified_557_factors() if t % q == 0)
    factors.extend(q for q in certified_563_factors() if t % q == 0)
    factors.extend(q for q in certified_569_factors() if t % q == 0)
    factors.extend(q for q in certified_571_factors() if t % q == 0)
    factors.extend(q for q in certified_577_factors() if t % q == 0)
    factors.extend(q for q in certified_587_factors() if t % q == 0)
    factors.extend(q for q in certified_593_factors() if t % q == 0)
    factors.extend(q for q in certified_599_factors() if t % q == 0)
    factors.extend(q for q in certified_601_factors() if t % q == 0)
    factors.extend(q for q in certified_617_factors() if t % q == 0)
    factors.extend(q for q in certified_653_factors() if t % q == 0)
    factors.extend(q for q in certified_653_exp8_factors() if t % q == 0)
    factors.extend(q for q in certified_653_exp33_factors() if t % q == 0)
    q81 = certified_653_exp81_factor()
    if t % q81 == 0:
        factors.append(q81)
    q1 = certified_653_exp1_chain_factor()
    if t % q1 == 0:
        factors.append(q1)
    factors.extend(q for q in certified_263_primes() if t % q == 0)
    large_269 = certified_269_prime()
    if t % large_269 == 0:
        factors.append(large_269)
    factors.extend(q for q in certified_269_successor_primes() if t % q == 0)
    factors.extend(q for q in certified_283_primes() if t % q == 0)
    factors.extend(q for q in certified_307_primes() if t % q == 0)
    large_313 = certified_313_prime()
    if t % large_313 == 0:
        factors.append(large_313)
    factors.extend(q for q in certified_401_primes() if t % q == 0)
    q409 = certified_409_prime()
    if t % q409 == 0:
        factors.append(q409)
    q419 = certified_419_chain_prime()
    if t % q419 == 0:
        factors.append(q419)
    factors.extend(q for q in certified_431_primes() if t % q == 0)
    for q in small_primes(100_001):
        if t%q:
            continue
        factors.append(q)
        while t%q==0:
            t//=q
    return tuple(factors)+split_small_moment(t)

def place_forced(p,a,tail,d):
    # The assigned indices record the positions in the increasing tail.
    # Reduced numerator factors in excess of the target must be canceled
    # by a still-missing denominator, hence by exactly one future prime.
    goal=d+1
    def visit(value,placed,seeds):
        empty=[i for i in range(len(tail)) if i not in placed]
        if not empty:
            if value==goal:
                yield p**a*prod(placed[i]**tail[i] for i in placed)
            return
        if value*prod(tail[i]+1 for i in empty)>=goal:
            return
        need=value.numerator//gcd(value.numerator,goal)
        unavailable=(p,)+tuple(placed.values())+small_primes(p)
        if any(need%q==0 for q in unavailable):
            return
        required=[q for q in seeds if need%q==0]
        if len(required)>len(empty):
            return
        def limits(i):
            lower=max([p]+[q for j,q in placed.items() if j<i])+1
            upper=min([q-1 for j,q in placed.items() if j>i],default=None)
            return lower,upper
        if required:
            r=min(required)
            for i in empty:
                low,high=limits(i)
                if r<low or (high is not None and high<r):
                    continue
                w=weight(r,tail[i])
                fresh=set(known_prime_divisors(w.numerator))
                yield from visit(value*w,dict(placed)|{i:r},seeds|fresh)
            return
        es=tuple(tail[i] for i in empty)
        caps=tuple(limits(i) for i in empty)
        fixed=p**a*prod(q**tail[i] for i,q in placed.items())
        for qs in descendants(p,es,value,goal,caps):
            yield fixed*prod(q**e for q,e in zip(qs,es))
    initial=weight(p,a)
    yield from visit(initial,{},set(known_prime_divisors(initial.numerator)))

def verify(p, a_min=1, a_max=None, tail_min=0, tail_max=None):
    answers=[]
    patterns=0
    stop = p if a_max is None else a_max
    for a in range(a_min, stop):
        tail_index = -1
        for tail in vectors((p-1)//a):
            if not tail:
                continue
            tail_index += 1
            if tail_index < tail_min or (tail_max is not None and tail_index >= tail_max):
                continue
            patterns+=1
            es=(a,)+tail
            d=prod(e+1 for e in es)
            if p == 593 and es == (148, 1, 1):
                assert certified_593_exceptional_shape()
                continue
            if p == 599 and es == (72, 1, 1, 1):
                assert certified_599_exceptional_shape()
                continue
            if p == 601 and es in ((12, 24, 1), (72, 1, 1, 1)):
                assert certified_601_exceptional_shapes()
                continue
            if p == 619 and es == (37, 1, 1, 1, 1):
                assert certified_619_exceptional_shape()
                continue
            # For odd nonsquares the target is odd. Every normalized
            # local triangular number must be odd.
            if p>2 and d%2==0 and any(e%4 in (2,3) for e in es):
                continue
            if (d+1)%forbidden_small_part(p,a):
                continue
            # If p exactly divides n, 2p+1 is prime and divides n.
            # The two normalized factors imply 3*d <= 4*p.
            if a==1 and (not is_prime(2*p+1) or 3*d>4*p):
                continue
            answers.extend(place_forced(p,a,tail,d))
    return patterns,sorted(answers)

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 37
    for p in range(2,limit+1):
        if is_prime(p):
            print(p,*verify(p),flush=True)



