"""A fixed enumeration, independent of the measured data and statistics."""
from collections import Counter
from itertools import count, islice
from math import gcd

import numpy as np

from .measure import array_metrics
from .data import map_pairs, write_rows
from .observations import classify_hints, roots, rounded_audit


def coefficients():
    for total in count(4):
        for a in range(2, total-1):
            b = total-a
            if b <= 2*a and gcd(a,b) == 1:
                yield a, b


def decimal_sum(v):
    s = np.zeros_like(v)
    while np.any(v):
        s += v % 10
        v = v // 10
    return s


def generated(p, q, parameters):
    n = p*q
    for j, (a,b) in enumerate(parameters, 1):
        linear, quadratic = a*p+b*q, a*p*p+b*q*q
        yield "linear", f"{a}p+{b}q", linear
        yield "quadratic", f"{a}p^2+{b}q^2", quadratic
        yield "mixed", f"{a}N+{b}(p-q)", a*n+b*(p-q)
        packed = a*p*p+b*q
        decoded = roots(packed//a)
        if not np.array_equal(decoded, p) or not np.array_equal((packed-a*decoded**2)//b, q):
            raise AssertionError("square-packing inverse")
        yield "square packing", f"{a}p^2+{b}q", packed
        yield "integer root", f"isqrt({a}p^2+{b}q^2)", roots(quadratic)
        yield "xor", f"({a}p) XOR ({b}q)", (a*p)^(b*q)
        yield "and", f"({a}p) AND ({b}q)", (a*p)&(b*q)
        yield "digit sum", f"digitsum({a}p+{b}q)", decimal_sum(linear)
        yield "predecessor gcd", f"gcd({a}(p-1),{b}(q-1))", np.gcd(a*(p-1),b*(q-1))
        yield "public modulus", f"N mod {2000+j}", n%(2000+j)


def wider_checks(rows, out):
    """Follow the initially singleton mixed rows through two nested ranges."""
    pending = [r for r in rows if r["template"] == "mixed" and r["lossless"]]
    outcomes = []
    census = []
    for bound in (5000, 10000):
        p, q = np.array(map_pairs(bound), dtype=np.int64).T
        n, gap = p*q, p-q
        survivors = []
        for row in pending:
            value = row["a"]*n + row["b"]*gap
            order = np.argsort(value, kind="stable")
            ordered = value[order]
            ties = np.flatnonzero(ordered[:-1] == ordered[1:])
            if not len(ties):
                survivors.append(row)
                continue
            i, j = order[ties[0]:ties[0]+2]
            outcomes.append((row["id"],row["formula"],bound,int(value[i]),
                             int(p[i]),int(q[i]),int(p[j]),int(q[j])))
        census.append(dict(p_exclusive=bound,pairs=len(p),tested=len(pending),
                           surviving=len(survivors)))
        pending = survivors
    for row in pending:
        outcomes.append((row["id"],row["formula"],"", "", "", "", "", ""))
    fields = ["id","formula","first_tested_collision_bound","value","p1","q1","p2","q2"]
    write_rows(out / "wider-checks.csv", [dict(zip(fields,r)) for r in sorted(outcomes)], fields)
    return census


def run_generator(pairs, out, size=10000):
    if not 1 <= size <= 10000:
        raise ValueError("choose a prefix between 1 and 10000")
    p, q = np.array(pairs, dtype=np.int64).T
    rows = []
    audits = []
    counts = Counter()
    prefixes = {}
    parameters = list(islice(coefficients(), (size+9)//10))
    for idx,(template,formula,values) in enumerate(islice(generated(p,q,parameters), size), 1):
        a,b = parameters[(idx-1)//10]
        result = array_metrics(values)
        row_id = f"G{idx:05d}"
        if template == "integer root":
            audits.append(rounded_audit(p, q, a, b, values, row_id))
        rows.append(dict(id=row_id, template=template, formula=formula,
                         a=a if template != "public modulus" else "",
                         b=b if template != "public modulus" else "",
                         from_N_alone=template == "public modulus",
                         inversion="fast" if template == "square packing" else "unknown", **result))
        counts[template] += int(result["lossless"])
        if idx in {500, 1000, size}:
            prefixes[str(idx)] = sum(counts.values())
    if len({r["formula"] for r in rows}) != size:
        raise ValueError("duplicate expression")
    write_rows(out / "generated.csv", rows)
    return dict(rows=size, evaluations=len(pairs)*size, lossless_by_prefix=prefixes,
                lossless_by_template=dict(counts), wider_mixed_checks=wider_checks(rows,out),
                with_product=classify_hints(rows, audits, out))
