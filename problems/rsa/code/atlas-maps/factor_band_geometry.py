"""Sawtooth factor-band geometry (sources A/B/C...) -- independent verification.

The factor-bands study learns the ratio R = q/p of a 2048-bit product from its
size alone, across anonymous sources (A narrow+overlap, B unrestricted, C wider
band, D narrow, E separated). The measured error reductions (A 76.7%, B 0.0%,
C 52.2%, ...) rest on three exact facts about the continuous size model; this
module reproduces and Monte-Carlo-verifies them, standard library only.

Scale each factor by 2^1024 into [1/2, 1]; the designated factor has density h,
the other is uniform on [1/2, 1]; z = N / 2^2048 is the normalized product.

1. Conditional ratio law.  With g(z) ∝ ∫_z^1 h(x)/x dx the marginal product
   density, the conditional CDF of R is exactly

        P(R <= r | z) = [ g(sqrt(z/r)) - g(sqrt(z r)) ] / g(z),   1 <= r <= 1/z.

2. One-guess accuracy limit (source B, unrestricted).  With two independent
   uniform factors, log R at fixed z is uniform on [0, -log z]. The best single
   estimate (harmonic mean of the support) has success probability, averaged over
   full-width products, [1 - e^-w - w/2]/D with w = log((1+e)/(1-e)),
   D = (1-log 2)/2 -- 6.38850043% for the ratio at e=1%, 12.52142659% for the
   larger factor (using 2w). This is the ceiling B cannot beat: unrestricted
   factors carry no band to exploit, so knowing the size gives 0% reduction.

3. Side-selection / isolation.  On the 1/v conditional density that the band
   model induces, a parent interval [l, l+2h] splits at its midpoint with

        P(left) = ln((l+h)/l) / ln((l+2h)/l),

   independent of the product -- the exact bias of each bisection turn.

Honest scope (the study's own): these are facts about *modeled sizes*. Knowing a
factor's size band sharpens a ratio forecast but "does not establish a
computational speedup for exact integer factorization." Nothing here factors N.
"""
from math import log, exp, sqrt
from random import Random


# --- the exact one-guess continuum limit (source B ceiling) ------------------
def one_guess_limit(e, larger=False):
    """Averaged success probability of the optimal single ratio (or larger-factor)
    estimate at relative tolerance e, for two independent uniform factors."""
    w = log((1 + e) / (1 - e))
    if larger:
        w = 2 * w
    D = (1 - log(2)) / 2
    if w <= log(2):
        return (1 - exp(-w) - w / 2) / D
    return 1.0


# --- the conditional ratio law for a uniform band h on [c, d] ----------------
def _G_uniform_band(a, c, d):
    """∫_a^1 h(x)/x dx for h uniform on [c,d] <= [1/2,1]  (unnormalized by 1/(d-c))."""
    lo = max(a, c)
    if lo >= d:
        return 0.0
    return log(d / lo)


def cond_ratio_cdf(r, z, c, d):
    """P(R <= r | z) under designated factor ~ Uniform[c,d], other ~ Uniform[1/2,1]."""
    g = lambda a: _G_uniform_band(a, c, d)
    gz = g(z)
    if gz <= 0:
        return float("nan")
    return (g(sqrt(z / r)) - g(sqrt(z * r))) / gz


def cond_ratio_median(z, c, d):
    """Conditional median of R given z (band-aware point forecast), by bisection."""
    lo, hi = 1.0, 1.0 / z
    for _ in range(60):
        mid = (lo + hi) / 2
        if cond_ratio_cdf(mid, z, c, d) < 0.5:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# --- side-selection bias on the 1/v density ----------------------------------
def side_left_probability(l, h):
    """P(a 1/v-distributed point in [l, l+2h] lands in the left half [l, l+h])."""
    return log((l + h) / l) / log((l + 2 * h) / l)


# --- Monte-Carlo verification ------------------------------------------------
def _verify(seed=0):
    rng = Random(seed)
    out = {}

    # (1) one-guess limit: exact constants + MC for unrestricted factors (source B)
    out["one_guess_ratio_1pct"] = round(100 * one_guess_limit(0.01), 8)
    out["one_guess_larger_1pct"] = round(100 * one_guess_limit(0.01, larger=True), 8)
    assert abs(out["one_guess_ratio_1pct"] - 6.38850043) < 1e-6
    assert abs(out["one_guess_larger_1pct"] - 12.52142659) < 1e-6
    e = 0.01
    T, hit, kept = 400000, 0, 0
    for _ in range(T):
        x = rng.uniform(0.5, 1.0); y = rng.uniform(0.5, 1.0)
        z = x * y
        if z < 0.5:
            continue
        kept += 1
        R = max(x, y) / min(x, y)
        rhat = 2.0 / (1.0 + z)
        if rhat * (1 - e) <= R <= rhat * (1 + e):
            hit += 1
    out["one_guess_MC_pct"] = round(100 * hit / kept, 3)
    assert abs(out["one_guess_MC_pct"] - out["one_guess_ratio_1pct"]) < 0.25, out

    # (2) conditional ratio law vs MC on a band (source-C-like [0.6,0.85])
    c, d = 0.6, 0.85
    z0, half = 0.72, 0.01
    rng = Random(seed + 1)
    samples = []
    while len(samples) < 60000:
        x = rng.uniform(c, d); y = rng.uniform(0.5, 1.0)
        z = x * y
        if z0 - half <= z <= z0 + half and z >= 0.5:
            samples.append(max(x, y) / min(x, y))
    worst = 0.0
    for r in (1.05, 1.1, 1.2, 1.35):
        if r > 1.0 / z0:
            continue
        emp = sum(1 for R in samples if R <= r) / len(samples)
        form = cond_ratio_cdf(r, z0, c, d)
        worst = max(worst, abs(emp - form))
    out["cond_ratio_law_max_abs_err"] = round(worst, 4)
    assert worst < 0.03, worst

    # (3) band knowledge reduces ratio error (A/C reduce; B ~ 0)
    def mean_abs_ratio_err(c, d, trials=40000, sd=5):
        rng = Random(sd)
        mid_err = band_err = n = 0.0
        while n < trials:
            x = rng.uniform(c, d); y = rng.uniform(0.5, 1.0)
            z = x * y
            if z < 0.5:
                continue
            n += 1
            R = max(x, y) / min(x, y)
            mid = 1.0 / sqrt(z)                    # z^(-1/2): geometric midpoint
            band = cond_ratio_median(z, c, d)      # band-aware
            mid_err += abs(mid - R); band_err += abs(band - R)
        return mid_err / n, band_err / n
    rows = {}
    for label, (c, d) in {"C_wider_band": (0.60, 0.85),
                          "A_narrow_band": (0.70, 0.76),
                          "B_unrestricted": (0.50, 1.00)}.items():
        m, b = mean_abs_ratio_err(c, d)
        rows[label] = {"midpoint_err": round(m, 5), "band_err": round(b, 5),
                       "reduction_pct": round(100 * (1 - b / m), 1)}
    out["band_reduction"] = rows
    assert rows["A_narrow_band"]["reduction_pct"] > rows["C_wider_band"]["reduction_pct"]
    assert abs(rows["B_unrestricted"]["reduction_pct"]) < 5.0     # unrestricted ~ 0

    # (4) side-selection / isolation: 1/v left-probability vs MC
    rng = Random(seed + 2)
    l, h = 0.5, 0.1
    T, left = 300000, 0
    ratio = (l + 2 * h) / l
    for _ in range(T):
        v = l * ratio ** rng.random()            # inverse-CDF sample of 1/v on [l,l+2h]
        if v < l + h:
            left += 1
    out["side_selection_formula"] = round(side_left_probability(l, h), 5)
    out["side_selection_MC"] = round(left / T, 5)
    assert abs(out["side_selection_formula"] - out["side_selection_MC"]) < 0.004
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(_verify(), indent=2))
    print("sawtooth factor-band geometry verified: one-guess limits (6.3885%% / "
          "12.5214%% at 1%%) exact and MC-matched; conditional ratio law matches "
          "simulation; band knowledge reduces ratio error (A>C, B~0); and the "
          "1/v side-selection bias matches the ln formula. Facts about modeled "
          "sizes -- no factoring speedup.")
