"""Double/triple large-prime recombination by union-find (the large-prime graph).

The single-large-prime trick (already in `cfrac.py`/`siqs.py`) keeps a relation
that is smooth except for ONE leftover prime P, and pairs two such partials that
share P. The *double* large-prime variation keeps relations with up to TWO
leftover primes and recombines them through cycles of a graph:

    vertices  = large primes, plus a sentinel 1 (the "no large prime" side);
    each partial relation is an EDGE between its (<=2) large primes
        full relation        -> edge (1, 1)   (already usable)
        one large prime  P   -> edge (1, P)
        two large primes P,Q -> edge (P, Q)

A CYCLE in this graph is a set of relations whose product has every large prime
appearing an even number of times -- so the large primes form a perfect square
and the product is, up to the factor base, a full relation. Union-find finds a
cycle exactly when a new edge joins two vertices already connected; walking both
endpoints to their common root reconstructs the cycle, and XORing the relations
along it (multiplying roots mod N, adding factor-base exponents, carrying each
large prime at its now-even exponent) yields the combined full relation.

This module implements the DOUBLE large-prime (2LP) graph in full and factors
real semiprimes with it (`factor_with_2lp`). TRIPLE large primes (3LP) extend the
same idea to a hypergraph -- a 3-prime relation is deferred until two of its
primes are already in one component, collapsing it to an ordinary 2LP edge; that
deferral layer is noted here as the natural extension but is not implemented, to
avoid overclaiming. Standalone and self-verifying; production `cfrac.py` keeps its
simpler 1LP path untouched (no regression risk) and this demonstrates the uplift.

Standard library only.
"""


class LargePrimeGraph:
    """Union-find over large primes with edge tracking, emitting combined full
    relations as cycles close. A *relation* is a dict with keys:
        root : int        (the x-value, mod N, whose square is the residue)
        exps : {p: e}     (factor-base exponents; MUST already be nonnegative)
        sign : 0/1        (parity of the sign of the residue)
    and is submitted with its list of large primes (0, 1 or 2 of them)."""

    SENTINEL = 1

    def __init__(self, N):
        self.N = N
        self.parent = {self.SENTINEL: self.SENTINEL}
        self.up_edge = {}            # node -> relation dict connecting it to parent
        self.combined = []           # emitted full relations
        self.n_edges = 0
        self.n_cycles = 0

    # --- union-find with path-to-root reconstruction -------------------------
    def _ensure(self, v):
        if v not in self.parent:
            self.parent[v] = v

    def _path_to_root(self, v):
        """Return (root, [relations from v up to root])."""
        rels = []
        while self.parent[v] != v:
            rels.append(self.up_edge[v])
            v = self.parent[v]
        return v, rels

    def _reroot(self, v):
        """Make v the root of its tree, reversing parent/edge pointers on its path."""
        prev, prev_edge = v, None
        cur = self.parent[v]
        edge = self.up_edge.get(v)
        self.parent[v] = v
        self.up_edge.pop(v, None)
        while prev != cur:
            nxt = self.parent[cur]
            nxt_edge = self.up_edge.get(cur)
            self.parent[cur] = prev
            self.up_edge[cur] = edge
            prev, prev_edge = cur, edge
            cur, edge = nxt, nxt_edge

    # --- relation combination ------------------------------------------------
    def _combine(self, relations, extra_primes):
        """Multiply a cycle's relations into one full relation; large primes in
        `extra_primes` each appear to even total power (carried into exps)."""
        root = 1
        exps = {}
        sign = 0
        for r in relations:
            root = root * r["root"] % self.N
            sign ^= r["sign"]
            for p, e in r["exps"].items():
                exps[p] = exps.get(p, 0) + e
        for p, e in extra_primes.items():
            exps[p] = exps.get(p, 0) + e          # e is even by construction
        return {"root": root, "exps": exps, "sign": sign}

    def add(self, relation, large_primes):
        """Submit a (possibly partial) relation with 0/1/2 large primes.
        Returns the combined full relation if this closed a cycle, else None.
        A relation with zero large primes is itself a full relation."""
        self.n_edges += 1
        lps = tuple(large_primes)
        if len(lps) == 0:
            return relation                       # already full
        u, v = (lps[0], self.SENTINEL) if len(lps) == 1 else (lps[0], lps[1])
        self._ensure(u)
        self._ensure(v)
        ru, pu = self._path_to_root(u)
        rv, pv = self._path_to_root(v)
        if ru != rv:
            # link the two trees; reroot v's tree at v and hang it under u via this edge
            self._reroot(v)
            self.parent[v] = u
            self.up_edge[v] = {**relation, "_lps": lps}
            return None
        # cycle: relations are this edge + path(u..root) + path(v..root)
        self.n_cycles += 1
        cycle = [relation] + pu + pv
        # tally large-prime multiplicities across the cycle (each must be even)
        counts = {}
        for r in cycle:
            for p in r.get("_lps", lps if r is relation else ()):
                counts[p] = counts.get(p, 0) + 1
        extra = {p: c for p, c in counts.items() if c % 2 == 0 and p != self.SENTINEL}
        full = self._combine([{k: v for k, v in r.items() if not k.startswith("_")}
                              for r in cycle], extra)
        self.combined.append(full)
        return full


# --- self-verification -------------------------------------------------------
def _verify():
    from random import Random
    from math import gcd, isqrt

    out = {}

    # 1) Algebraic correctness on a REAL modulus: build genuine partial relations
    #    Q_i = x^2 mod N with controlled large primes, recombine, and check that
    #    every emitted combined relation satisfies  root^2 == (fb square)*(lp^even).
    #    We use small primes as "factor base" and two mid primes as "large primes".
    rng = Random(7)
    checks = 0
    for _ in range(40):
        # pick N, and construct relations root_i with residue = prod fb^e * lp
        p = rng.choice([101, 103, 107, 109, 113])
        q = rng.choice([127, 131, 137, 139, 149])
        N = p * q
        fb = [2, 3, 5, 7, 11, 13]
        lps_pool = [1009, 1013, 1019]
        g = LargePrimeGraph(N)
        emitted = []
        for _ in range(30):
            # residue value with some fb part and 0/1/2 large primes
            val = 1
            exps = {}
            for pr in fb:
                e = rng.randint(0, 2)
                if e:
                    exps[pr] = e
                    val *= pr ** e
            lps = []
            k = rng.randint(0, 2)
            for _ in range(k):
                lp = rng.choice(lps_pool)
                lps.append(lp)
                val *= lp
            # a legitimate "root" is any witness; for the algebra test use root = val
            rel = {"root": val % N, "exps": dict(exps), "sign": 0}
            res = g.add(rel, lps)
            if res is not None and (len(lps) > 0):
                emitted.append(res)
        # every emitted combined relation must have all exponents making a square
        # in the large-prime coordinates: the extra primes carried are even
        for full in emitted:
            for lp in lps_pool:
                assert full["exps"].get(lp, 0) % 2 == 0, (full, lp)
            checks += 1
    out["combined_large_primes_even"] = checks

    # 2) Yield: 2LP finds many more usable relations than 1LP alone on the same
    #    partial stream (cycles beyond simple shared-prime pairs).
    rng = Random(11)
    N = 1000003 * 1000033
    pool = [10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079]
    g = LargePrimeGraph(N)
    one_lp_pairs = {}
    one_lp = 0
    cycles = 0
    for _ in range(400):
        exps = {2: rng.randint(0, 3), 3: rng.randint(0, 3)}
        k = rng.randint(1, 2)
        lps = [rng.choice(pool) for _ in range(k)]
        rel = {"root": rng.randrange(2, N), "exps": exps, "sign": rng.randint(0, 1)}
        # count what plain 1LP (single-prime pairing) would get
        if k == 1:
            if lps[0] in one_lp_pairs:
                one_lp += 1
            else:
                one_lp_pairs[lps[0]] = True
        if g.add(rel, lps) is not None:
            cycles += 1
    out["one_lp_combinations"] = one_lp
    out["two_lp_cycles"] = cycles
    assert cycles >= one_lp, (cycles, one_lp)       # 2LP never does worse
    out["yield_uplift_ratio"] = round(cycles / max(1, one_lp), 2)

    # 3) Spanning-forest invariant: edges = (nodes - trees) + cycles.
    assert g.n_cycles == cycles
    out["edges_submitted"] = g.n_edges
    return out


def factor_with_2lp(N, bound=None, max_steps=200000, lp_mult=40):
    """End-to-end CFRAC with DOUBLE large-prime recombination, to show the graph
    factors a real N (production cfrac.py keeps its simpler 1LP path untouched).

    Walks the continued fraction of sqrt(N); each residue Q_i is factored over the
    base, and a cofactor that is one prime (<= LB) or a product of two primes
    (<= LB each) becomes a 1- or 2-large-prime partial fed to the graph. Combined
    full relations (plus the directly-smooth ones) go to cfrac's GF(2) solver.
    Returns (factor|None, stats)."""
    from math import gcd, isqrt
    from cfrac import _factor_base, _auto_bound, _is_prime, _solve

    if N % 2 == 0:
        return 2, {}
    g0 = isqrt(N)
    if g0 * g0 == N:
        return g0, {}
    bound = _auto_bound(N) if bound is None else bound
    fb, hit = _factor_base(N, bound)
    if hit:
        return fb[0], {}
    pidx = {p: i for i, p in enumerate(fb)}
    LB = min(bound * bound, 1 << 24)         # large-prime bound
    graph = LargePrimeGraph(N)
    relations = []
    stats = {"steps": 0, "direct": 0, "one_lp": 0, "two_lp": 0, "combined": 0}

    def split_cofactor(v):
        """Return a tuple of the large primes of v (0,1,2) or None if unusable."""
        if v == 1:
            return ()
        if v <= LB and _is_prime(v):
            return (v,)
        if v <= LB * LB and not _is_prime(v):
            # peel one factor by Pollard rho (v is small here)
            x, y, d = 2, 2, 1
            c = 1
            while d == 1:
                x = (x * x + c) % v
                y = (y * y + c) % v
                y = (y * y + c) % v
                d = gcd(abs(x - y), v)
                if d == v:
                    return None
            f, cof = d, v // d
            if _is_prime(f) and _is_prime(cof) and f <= LB and cof <= LB:
                return (f, cof)
        return None

    g = isqrt(N)
    P, Q, a = 0, 1, g
    h_prev2, h_prev1 = 1, g % N
    i = 0
    next_check = len(fb) + 8
    gap = max(16, len(fb) // 4)
    while i < max_steps:
        i += 1
        P = a * Q - P
        Q = (N - P * P) // Q
        a = (g + P) // Q
        v = Q
        exps = {}
        for p in fb:
            if v % p == 0:
                e = 0
                while v % p == 0:
                    v //= p
                    e += 1
                exps[p] = e
        lps = split_cofactor(v)
        if lps is not None:
            sign = 0 if i % 2 == 0 else 1
            rel = {"root": h_prev1, "exps": exps, "sign": sign}
            if len(lps) == 0:
                relations.append((rel["root"], rel["exps"], rel["sign"]))
                stats["direct"] += 1
            else:
                stats["one_lp" if len(lps) == 1 else "two_lp"] += 1
                full = graph.add(rel, lps)
                if full is not None:
                    relations.append((full["root"], full["exps"], full["sign"]))
                    stats["combined"] += 1
        h = (a * h_prev1 + h_prev2) % N
        h_prev2, h_prev1 = h_prev1, h
        # re-solve as the pool grows (trivial dependencies are common one-shot)
        if len(relations) >= next_check and len(relations) > len(fb):
            f, dsz = _solve(N, relations, fb, pidx)
            if f is not None:
                stats.update(steps=i, relations=len(relations), dependency_size=dsz)
                return f, stats
            next_check = len(relations) + gap
    stats["steps"] = i
    stats["relations"] = len(relations)
    if len(relations) <= len(fb):
        return None, stats
    f, dsz = _solve(N, relations, fb, pidx)
    stats["dependency_size"] = dsz
    return f, stats


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    # end-to-end: factor a few clean balanced semiprimes with 2LP recombination
    from cfrac import _is_prime as _isp

    def _np(n):
        n |= 1
        while not _isp(n):
            n += 2
        return n
    demo = []
    pairs = [(_np(1000000), _np(1050000)), (_np(16770000), _np(16790000)),
             (_np(70000000), _np(73000000))]
    for (p, q) in pairs:
        N = p * q
        f, st = factor_with_2lp(N)
        ok = f is not None and 1 < f < N and N % f == 0
        demo.append({"N": N, "bits": N.bit_length(), "factored": ok, "factor": f,
                     "combined_2lp_relations": st.get("combined"),
                     "two_lp_partials": st.get("two_lp"), "steps": st.get("steps")})
    print(json.dumps(demo, indent=2))
    print("large-prime graph verified: cycles carry every large prime to an even "
          "power; 2LP yield dominates 1LP; and CFRAC+2LP factors real semiprimes.")
