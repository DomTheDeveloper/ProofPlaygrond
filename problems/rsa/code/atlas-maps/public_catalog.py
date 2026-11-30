"""All current A expressions, evaluated on an arbitrary integer without factor inputs."""
import json
from bisect import bisect_right
from math import gcd,isqrt
from geniustree import MODULI,digit_function,digits,prime_prefix,primes_through,public_quartic_moment,gap120

SIEVE="O(x*log^2(2x)*loglog(3x)) bits for sieve through x"
NTH="O(j*log^4(2j)) bits for prime-index sieve, j=index"
PSET="O(D*log^3(2D)) bit prefix sieve, O(D*log^2(2D)) bits"
HSET="O(2^(t/2)*(t+1)^4) bits for trial-division totient chain"
DIGIT="O(b^2+D*log^2(2D)) bits, fixed chart, plus cold setup"
NONE="none beyond input"


def cost_tier(group,expr,cost,source="N"):
    if group == "residue crossings":
        return "family-specific costs in costs.crossings"
    if group == "Eisenstein norm":
        return "method and certificate dependent; see costs.minus3"
    if group=="full hyperoperation":
        return "output-sensitive in L"
    if group=="full power" or group=="higher power with full N":
        return "2^O(b) sufficient for specified evaluator"
    if group in ("prime index","prime indices / tooth","prime-indexed") or expr in ("pi(N)","prime(N)"):
        return "2^O(b) cold bound"
    if cost.startswith("O(1)") or expr=="(p^q*q^p) mod N":
        return "O(1) under stated promise"
    if cost.startswith("O(b) ") or group in ("gap chart","Legendre product","gcd probe","prime-base power","conditional quartic moment","prime count","prime lookup") or expr in ("N","2*N"):
        return "O(b) fixed auxiliary prime or simple integer"
    if group in ("floor geometry","reversed argument power") or "b^3" in cost:
        return "poly(b) explicit bound in cost column"
    return "O(b^2) conservative fixed-chart bound"


def public_catalog(n, sieve_index_limit=100000, *, minus3=None, crossings=None):
    ds=digits(n)
    records=[]
    def add(group,expr,online,setup,val,source="N"):
        # Preserve enormous exact outputs in a Python-independent, base-explicit format.
        if isinstance(val,int) and val.bit_length()>13000:
            val=hex(val)
        records.append({"id":"A"+str(len(records)+1),"class":group,"expression":expr,"input":source,
                        "online_bit_cost":online,"cold_setup_bit_cost":setup,"value":val,"tier":cost_tier(group,expr,online,source)})
    for ell in MODULI:
        for shift in (0,1,4):
            for rev in (False,True):
                for r in (2,3,4,5):
                    expr=f"sum_i H{r}(prime(i+{shift}),digit_{'right' if rev else 'left'}(N,i)) mod {ell}"
                    add("prime-weighted digits",expr,DIGIT,PSET+" + "+HSET,digit_function(ds,r,ell,shift,rev))
        add("prime count",f"pi(N mod {ell}^2)","O(b*t+t^2) with precomputed sorted primes",SIEVE+", x=ell^2",
            bisect_right(primes_through(ell**2),n%(ell**2)))
        add("prime lookup",f"prime(1+N mod {ell})","O(b*t+t^2) after table",NTH+", j=ell",prime_prefix(ell)[n%ell])
        c=pow(n,(ell-1)//2,ell)
        add("Legendre product",f"Legendre(N,{ell})","O(b*t+t^3)",NONE,0 if not c else 1 if c==1 else -1)
        add("gcd probe",f"gcd(N,{ell})","O(b*t+t^2)",NONE,gcd(n,ell))
        add("digit residue",f"alternating sum_i prime(i)*digit_left(N,i) mod {ell}",DIGIT,PSET,
            sum((-1 if i%2 else 1)*a*d for i,(a,d) in enumerate(zip(prime_prefix(len(ds)),ds)))%ell)
        add("floor geometry",f"floor(sqrt({ell}*N)) mod {ell}","O((b+t)^3)",NONE,isqrt(ell*n)%ell)
        add("prime-base power",f"2^(N mod ({ell}-1)) mod {ell}","O(b*t+t^3)",NONE,pow(2,n%(ell-1),ell))
        if ell%4==1:
            z=public_quartic_moment(n,ell)
            add("conditional quartic moment",f"2*N^(({ell}-1)/4) mod {ell} if Legendre(N,{ell})=-1",
                "O(b*t+t^3)",NONE,z if z is not None else "outside stated domain")
    for expr,v,c in [("number of decimal digits",len(ds),"O(b^2) including decimal decoding"),
                     ("sum of decimal digits",sum(ds),"O(b^2) including decimal decoding"),
                     ("10-bin decimal histogram",[ds.count(i) for i in range(10)],"O(b^2) including decoding"),
                     ("N mod 2",n&1,"O(1) resident binary N"),("N",n,"O(b) to copy"),
                     ("N^2",n*n,"O(b^2)"),("2*N",2*n,"O(b)"),("N^3",n**3,"O(b^2)"),
                     ("isqrt(N)",isqrt(n),"O(b^3) conservative")]:
        add("public arithmetic",expr,c,NONE,v)
    for rev in (False,True):
        for r in (2,3):
            add("exact digit sums",f"sum H{r}(prime(i),digit_{'right' if rev else 'left'}(N,i))",
                "O(b^2+D*log^2(2D)) fixed radix",PSET,digit_function(ds,r,reverse=rev))
    add("reversed argument power","sum digit_left(N,i)^prime(i)","O(b^2+D^3*log^5(2D))",PSET,
        sum(pow(d,a) for d,a in zip(ds,prime_prefix(len(ds)))))
    admit=n<=sieve_index_limit
    add("prime count","pi(N)",SIEVE+", x=N",NONE,len(primes_through(n)) if admit else "deferred beyond declared sieve ceiling")
    add("prime lookup","prime(N)",NTH+", j=N",NONE,prime_prefix(n)[-1] if admit else "deferred beyond declared sieve ceiling")
    add("public Fermat product","0 = (p^q*q^p) mod N on distinct-prime semiprimes","O(1) on promise",NONE,
        "0 under the distinct-prime semiprime promise")
    gap=gap120(n)
    add("gap chart","compatible (p-q) mod 120 when N mod 120=97","O(b) fixed modulus",NONE,
        gap if gap is not None else "outside stated domain")
    for expr in ("p mod 31","q mod 31","p+q"):
        add("controlled probe",expr,"O(b^2) given labels",NONE,"factor labels required","factor label supplied")
    if minus3 is not None:
        label = minus3["under_semiprime_promise"]
        for expr, field in (("is -3 square modulo N?", "minus3_is_square"),
                            ("(p+q) mod 3", "sum_mod_3")):
            value = {"status": minus3["status"], "value": label[field] if label else None}
            add("Eisenstein norm", expr, "shared evaluation in costs.minus3; O(1) to reuse",
                NONE, value, "N, under the distinct-primes-greater-than-3 promise")
    if crossings is not None:
        def crossing(expr, value, source="N"):
            add("residue crossings", expr, "shared evaluation in costs.crossings", NONE, value, source)

        for m, value in crossings["residues"].items():
            crossing(f"N mod {m}", value)
        for a, value in crossings["kronecker"].items():
            crossing(f"Kronecker({a},N)", value)
        crossing("order-three character N^2 mod 7", crossings["order_3_character_mod_7"])
        crossing("kernel size of cubing on units mod N", crossings["cubing_under_minus3_promise"],
                 "N, under the distinct-primes-greater-than-3 promise")
        crossing("Lucas U_k and V_k mod N", crossings["lucas"])
        crossing("is N a sum of two integer squares?", crossings["two_squares"])
        crossing("factor residues mod 4 and sum mod 8", crossings["under_distinct_odd_prime_promise"],
                 "N, under the distinct-odd-prime semiprime promise")
    return records
