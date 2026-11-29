"""Test disjoint exact windows on the reduced fixed-field norm arc of number 15."""
from collections import Counter
from hashlib import sha256, shake_256
import json
from math import isqrt
from pathlib import Path
from norm3 import interval, sixth_root, slopes, tangent_window


def run(n, order=2048, levels=8, local_count=4096):
    edges = []
    coverage = last = count = 0
    digest = sha256()
    points = set()
    for u,v in slopes(order):
        left, right, observed = tangent_window(n, u, v, levels)
        assert last < left <= right
        coverage += right-left+1
        last = right
        count += 1
        points.update(observed)
        digest.update(f'{u} {v} {left} {right}\n'.encode())
        if u == 0 or v <= 10:
            edges.append(dict(slope=[u,v],left=str(left),right=str(right),width_bits=(right-left+1).bit_length()))
    radius = sixth_root(n)
    domain = isqrt(n//2)
    local_coverage = local_checks = 0
    bins = Counter()
    local_digest = sha256()
    local_ends = []
    for i in range(local_count):
        raw = shake_256(f'norm-3/{n}/{i}'.encode()).digest((n.bit_length()+7)//8)
        center = radius + 1 + int.from_bytes(raw,'big') % (domain-2*radius)
        left, right = center-radius, center+radius
        observed, tests = interval(n,left,right,radius)
        points.update(observed)
        bins[tests] += 1
        local_checks += tests
        local_coverage += right-left+1
        local_ends.append((left,right))
        local_digest.update(f'{i} {left} {right} {tests}\n'.encode())
    assert all(a[1] < b[0] for a,b in zip(sorted(local_ends),sorted(local_ends)[1:]))
    # Second sorted pass certifies no local interval overlaps any rational-tangent interval.
    local_ends.sort()
    j = 0
    for u,v in slopes(order):
        det = v*v - 3*u*u
        bottom = isqrt(det*n//3)
        first = bottom + (3*bottom*bottom != det*n)
        top = first+levels-1
        edge = isqrt(v*v*(3*top*top-det*n))
        lo = max(1,-((edge-3*u*top)//det))
        hi = min(domain,(edge+3*u*top)//det)
        while j < len(local_ends) and local_ends[j][1] < lo:
            j += 1
        assert j == len(local_ends) or hi < local_ends[j][0]
    return dict(n=str(n), farey_order=order, levels=levels, tangent_windows=count,
                tangent_levels=count*levels, tangent_x_covered=str(coverage), tangent_sha256=digest.hexdigest(),
                examples=edges,local_windows=local_count, local_radius=str(radius), local_levels=local_checks,
                local_level_histogram=bins, local_x_covered=str(local_coverage),local_sha256=local_digest.hexdigest(),
                disjoint_total_x=str(coverage+local_coverage), domain_x=str(domain), points=sorted(points))


if __name__ == '__main__':
    n = int(json.loads(Path(__file__).with_name('number-15.json').read_text())['n'])
    print(json.dumps(run(n),indent=2))
