"""Does any cheap N-only feature predict the factor gap, generalizing to fresh
inputs? This is the 'public localization' question: the sum-sign comparator is
exact given an estimate s-hat of S=p+q, and the trivial estimate 2*ceil(sqrt N)
is useless on its own (it gives -(R-sqrt N)^2 <= 0). A useful locator needs the
GAP. Here we measure, honestly, whether cheap N-only signals carry gap
information that generalizes.

Method: generate random semiprimes N=pq (p,q independent random primes of the
same bit size, so the gap varies widely), extract cheap N-only features, and
report (a) each feature's Pearson correlation with the normalized gap on a fresh
sample, and (b) whether a least-squares fit of those features, trained on one
set, beats the mean-gap baseline on a disjoint test set (out-of-sample R^2).

Expectation, stated up front: for independently generated semiprimes the gap is
essentially unpredictable from cheap features, so correlations ~ 0 and
out-of-sample R^2 <= 0. A positive, repeatable R^2 would be real evidence of a
locator and should be chased; its absence confirms where the difficulty lives.
Pure standard library. Factors are used only to compute the target.
"""
import random
from math import isqrt

SMALL = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rand_prime(bits, rng):
    while True:
        c = rng.randrange(1 << (bits - 1), 1 << bits) | 1
        if is_prime(c):
            return c


def features(N):
    """Cheap N-only features, all O(poly log N)."""
    root = isqrt(N)
    # fractional part of sqrt(N), scaled: (N - root^2) / (2 root)  in [0,1)
    frac_sqrt = (N - root * root) / (2 * root) if root else 0.0
    feats = [frac_sqrt, (root & 1), ((N >> 1) & 1), ((N >> 2) & 1)]
    feats += [(N % m) / m for m in SMALL]              # residue features
    feats += [(root % m) / m for m in SMALL[:6]]       # root residues
    return feats


def sample(n, bits, rng):
    X, y = [], []
    for _ in range(n):
        p = rand_prime(bits, rng)
        q = rand_prime(bits, rng)
        if p == q:
            continue
        N = p * q
        gap = abs(p - q) / isqrt(N)      # normalized factor gap
        X.append(features(N)); y.append(gap)
    return X, y


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n; my = sum(ys) / n
    cov = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    vx = sum((a - mx) ** 2 for a in xs); vy = sum((b - my) ** 2 for b in ys)
    return cov / (vx * vy) ** 0.5 if vx > 0 and vy > 0 else 0.0


def normal_equations(X, y):
    """Least squares with a bias column, via Gaussian elimination (stdlib)."""
    d = len(X[0]) + 1
    A = [[0.0] * d for _ in range(d)]
    bvec = [0.0] * d
    for row, t in zip(X, y):
        r = row + [1.0]
        for i in range(d):
            bvec[i] += r[i] * t
            for j in range(d):
                A[i][j] += r[i] * r[j]
    for i in range(d):          # tiny ridge for stability
        A[i][i] += 1e-9
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]; bvec[col], bvec[piv] = bvec[piv], bvec[col]
        if abs(A[col][col]) < 1e-15:
            continue
        for r in range(d):
            if r != col:
                f = A[r][col] / A[col][col]
                for c in range(col, d):
                    A[r][c] -= f * A[col][c]
                bvec[r] -= f * bvec[col]
    return [bvec[i] / A[i][i] if abs(A[i][i]) > 1e-15 else 0.0 for i in range(d)]


def r2_out_of_sample(w, X, y):
    my = sum(y) / len(y)
    ss_tot = sum((t - my) ** 2 for t in y)
    ss_res = sum((t - (sum(wi * xi for wi, xi in zip(w, row + [1.0])))) ** 2
                 for row, t in zip(X, y))
    return 1 - ss_res / ss_tot if ss_tot > 0 else 0.0


def run(bits=20, n_train=1500, n_test=1500, seed=12345):
    rng = random.Random(seed)
    Xtr, ytr = sample(n_train, bits, rng)
    Xte, yte = sample(n_test, bits, rng)
    names = (["frac_sqrt", "root_bit0", "N_bit1", "N_bit2"]
             + [f"N%{m}" for m in SMALL] + [f"root%{m}" for m in SMALL[:6]])
    cols = list(zip(*Xtr))
    corrs = sorted(((abs(pearson(list(c), ytr)), nm) for c, nm in zip(cols, names)),
                   reverse=True)
    w = normal_equations(Xtr, ytr)
    r2 = r2_out_of_sample(w, Xte, yte)
    return {"bits": bits, "n_train": n_train, "n_test": n_test,
            "top_feature_correlations": [(round(c, 4), nm) for c, nm in corrs[:5]],
            "max_abs_correlation": round(corrs[0][0], 4),
            "out_of_sample_R2": round(r2, 4),
            "verdict": ("no generalizing gap signal (R2<=0): localization "
                        "difficulty confirmed" if r2 <= 0.01 else
                        "POSITIVE out-of-sample R2 -- investigate as a locator")}


if __name__ == "__main__":
    import json
    for bits in (16, 20, 24):
        print(json.dumps(run(bits=bits)))
