"""Examples for both input directions, including OEIS A000040, and bit-length bins."""
from collections import defaultdict
import csv
from math import gcd, isqrt
from statistics import fmean, median

from .data import primes_up_to, write_rows


def prime_at(k):
    if k < 1:
        raise ValueError("prime indices begin at one")
    limit = 2
    while True:
        primes = primes_up_to(limit)
        if len(primes) >= k:
            return primes[k-1]
        limit *= 2


def input_examples(out):
    p, q = 13, 11
    n = p*q
    phi = (p-1)*(q-1)
    pi_p = len(primes_up_to(p))
    table = [
        ("A1", "N", "N mod 2", n & 1, "O(1)", "low bit"),
        ("A1", "N", "floor(sqrt(N))", isqrt(n), "O(b^3)", "binary-search bound"),
        ("A1", "N", "2^N mod N", pow(2, n, n), "O(b^3)", "binary powering"),
        ("A1", "N", "prime(N)", prime_at(n), "O(P_N log^2(P_N))", "doubling sieve; P_k is the k-th prime"),
        ("A1", "N", "pi(N)", len(primes_up_to(n)), "O(N*b^2)", "sieve to N"),
        ("A2", "N and phi(N)", "N+1-phi(N)", n+1-phi, "O(b)", "exact sum when the extra value is supplied"),
        ("A2", "N and p", "N div p", n//p, "O(b^2)", "exact quotient"),
        ("A2", "N and integer y (here 2q)", "gcd(N,y)", gcd(n, 2*q), "O(b^3) for y of O(b) bits", "auxiliary argument may contain a factor"),
        ("B1", "p,q", "(p mod 2,q mod 2)", (p%2,q%2), "O(1)", "low bits"),
        ("B1", "p,q", "(p+q,p-q)", (p+q,p-q), "O(b)", "sum and difference"),
        ("B1", "p,q", "tooth label p", p, "O(b)", "write the larger prime"),
        ("B1", "p,q", "nonempty tooth ordinal pi(p)-1", pi_p-1, "O(p*log^2(p))", "3 labels the first nonempty tooth"),
        ("B1", "p,q", "prime(p)", prime_at(p), "O(P_p log^2(P_p))", "OEIS A000040 at the larger prime"),
        ("B2", "p,q,N", "(p^2*q)/N", (p*p*q)//n, "O(b^2)", "equals p on the promised product"),
        ("B2", "p,q,N", "(N,p+q)", (n,p+q), "O(b)", "quadratic inversion"),
        ("B2", "p,q,N", "N-(p-q)", n-(p-q), "O(b)", "product with a signed gap adjustment"),
    ]
    write_rows(out/"input-examples.csv",
               [dict(section=section, supplied=inputs, expression=expr, value=value, bit_time=cost, method=why)
                for section, inputs, expr, value, cost, why in table])


def work_by_bits(out):
    groups = defaultdict(list)
    with (out/"blind-work.csv").open() as source:
        for row in csv.DictReader(source):
            groups[int(row["N"]).bit_length()].append(int(row["popped"]))
    write_rows(out/"work-by-bit-length.csv",
               [dict(bits=b, pairs=len(values), mean_popped=fmean(values),
                     median_popped=median(values), max_popped=max(values))
                for b, values in sorted(groups.items())])
