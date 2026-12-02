#!/usr/bin/env python3
"""Bounded exact checks for abstract finite-count residual certificates.

All coordinates are fixed rational synthetic supports appearing below.  This
script has no target-input interface, network calls, hidden-coordinate
evaluator, or factor-recovery routine.  Python standard library only.
"""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import hashlib
import json
import platform
import time


def add(a, b):
    out = [F(0)] * max(len(a), len(b))
    for j, value in enumerate(a):
        out[j] += value
    for j, value in enumerate(b):
        out[j] += value
    return out


def scale(a, value):
    return [value * x for x in a]


def multiply(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            out[j + k] += x * y
    return out


def evaluate(poly, x):
    value = F(0)
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def moments(coords, degree):
    result = [F(0)] * (degree + 1)
    for z in coords:
        power = F(1)
        for j in range(degree + 1):
            result[j] += power
            power *= z
    return [x / len(coords) for x in result]


def from_moments(poly, mu, count):
    return count * sum((a * b for a, b in zip(poly, mu)), F(0))


def majority_r(m):
    # R_m(z) = z sum_{j=0}^m binom(2j,j)/4^j * (1-z^2)^j.
    result = [F(0)] * (2 * m + 2)
    for j in range(m + 1):
        coefficient = F(comb(2 * j, j), 4 ** j)
        for k in range(j + 1):
            result[2 * k + 1] += coefficient * comb(j, k) * (-1) ** k
    return result


def legendre_r(gamma, k):
    # Same stable polynomial recurrence as the previous round.
    t = (1 - gamma) / (1 + gamma)
    g = [-(1 + gamma * gamma) / (1 + gamma) ** 2,
         F(0), 2 / (1 + gamma) ** 2]
    qs = [[F(1)]]
    if k:
        qs.append(g)
    for j in range(1, k):
        qs.append(add(scale(multiply(g, qs[-1]), F(2 * j + 1, j + 1)),
                      scale(qs[-2], -F(j, j + 1) * t * t)))
    summed = [F(0)]
    for j, poly in enumerate(qs):
        summed = add(summed, scale(poly, F(2 * (-1) ** j) / (1 + gamma)))
    return [F(0)] + summed


def nearest_integer(x):
    value = x + F(1, 2)
    return value.numerator // value.denominator


def nonlinear_bound_holds(error, defect):
    # For 0 <= D <= 1, e <= (1-sqrt(1-D))/2 is exactly equivalent to
    # 2e <= 1 and (1-2e)^2 >= 1-D.  No floating-point/root comparison.
    return (F(0) <= defect <= 1 and 2 * error <= 1
            and (1 - 2 * error) ** 2 >= 1 - defect)


def record(value):
    return {"exact": str(value), "decimal_display": float(value)}


def main():
    started = time.perf_counter()
    checks = dict(polynomial_identities=0, coefficient_bounds=0,
                  pointwise_majority=0, aggregate_nonlinear=0,
                  cheap_envelope_nonlinear=0,
                  sharpness=0, moment_identities=0,
                  robust_noise_corners=0, legendre_residual=0,
                  sign_counterexamples=0)

    # Continuum statements are proved in proof_notes.txt.  These finite exact
    # grids check the implementation and all stated coefficient identities.
    for m in range(13):
        rpoly = majority_r(m)
        derivative = [(j + 1) * rpoly[j + 1] for j in range(len(rpoly) - 1)]
        am = F((2 * m + 1) * comb(2 * m, m), 4 ** m)
        expected = [F(0)] * (2 * m + 1)
        for j in range(m + 1):
            expected[2 * j] = am * comb(m, j) * (-1) ** j
        assert derivative == expected
        checks["polynomial_identities"] += 1
        norm = sum(map(abs, rpoly))
        assert norm == sum((F(comb(2 * j, j), 2 ** j) for j in range(m + 1)), F(0))
        assert norm <= 2 ** (m + 1) - 1
        assert all(4 ** m % c.denominator == 0 for c in rpoly)
        assert sum(map(abs, multiply(rpoly, rpoly))) == norm * norm
        checks["coefficient_bounds"] += 4
        for denominator in (8, 17, 31):
            for numerator in range(-denominator, denominator + 1):
                z = F(numerator, denominator)
                r = evaluate(rpoly, z)
                assert abs(r) <= 1
                assert (r == 0) == (z == 0)
                assert r * z >= 0
                defect = 1 - r * r
                envelope = (1 - z * z) ** (m + 1)
                assert 0 <= defect <= envelope
                error = abs((1 + r) / 2 - int(z > 0))
                assert nonlinear_bound_holds(error, defect)
                checks["pointwise_majority"] += 1

    for m in range(7):
        rpoly = majority_r(m)
        for count in (1, 2, 4, 8, 16):
            coords = [(-1 if j % 3 == 0 else 1) * F(count + j + 1, 2 * count + 1)
                      for j in range(count)]
            rs = [evaluate(rpoly, z) for z in coords]
            defect = sum((1 - r * r for r in rs), F(0))
            estimate = sum(((1 + r) / 2 for r in rs), F(0))
            truth = sum(z > 0 for z in coords)
            envelope = sum(((1 - z * z) ** (m + 1) for z in coords), F(0))
            if envelope <= 1:
                assert nonlinear_bound_holds(abs(estimate - truth), envelope)
                checks["cheap_envelope_nonlinear"] += 1
            if defect <= 1:
                assert nonlinear_bound_holds(abs(estimate - truth), defect)
                if defect < 1:
                    assert nearest_integer(estimate) == truth
                checks["aggregate_nonlinear"] += 1

    # Sharpness on rational instances: a single partial residual, endpoints
    # elsewhere, all negative.  The squared inequality is exact equality.
    for a in (F(0), F(1, 1024), F(1, 7), F(1, 2), F(7, 8), F(1)):
        coords = [-a, -F(1), -F(1), -F(1)]
        estimate = sum(((1 + z) / 2 for z in coords), F(0))
        defect = sum((1 - z * z for z in coords), F(0))
        truth = sum(z > 0 for z in coords)
        error = abs(estimate - truth)
        assert nonlinear_bound_holds(error, defect)
        assert (1 - 2 * error) ** 2 == 1 - defect
        checks["sharpness"] += 1

    # A fixed two-point example where the new residual certifies and the
    # previous power envelope does not, at the same estimator m=1.
    coords = [F(13, 25), F(53, 100)]
    rpoly = majority_r(1)
    hpoly = add([F(1, 2)], scale(rpoly, F(1, 2)))
    dpoly = add([F(1)], scale(multiply(rpoly, rpoly), -1))
    mu = moments(coords, len(dpoly) - 1)
    estimate = from_moments(hpoly, mu, len(coords))
    defect = from_moments(dpoly, mu, len(coords))
    previous_envelope = sum(((1 - z * z) ** 2 for z in coords), F(0))
    assert defect < 1 < previous_envelope
    assert estimate == sum((evaluate(hpoly, z) for z in coords), F(0))
    assert defect == sum((evaluate(dpoly, z) for z in coords), F(0))
    assert nonlinear_bound_holds(abs(estimate - 2), defect)
    assert nearest_integer(estimate) == 2
    checks["moment_identities"] += 2
    two_point_result = dict(count=2, coordinates=list(map(str, coords)),
                            estimator_degree=3, previous_envelope_degree=4,
                            new_residual_degree=6, estimate=record(estimate),
                            residual=record(defect),
                            previous_envelope=record(previous_envelope),
                            actual_error=record(abs(estimate - 2)))

    odd_delta, even_delta = F(1, 2 ** 16), F(1, 2 ** 20)
    norm = sum(map(abs, rpoly))
    ea = len(coords) * norm * odd_delta / 2
    ed = len(coords) * norm * norm * even_delta
    for odd_sign in (-1, 1):
        for even_sign in (-1, 1):
            observed = list(mu)
            for j in range(1, len(observed)):
                coeff = hpoly[j] if j < len(hpoly) else F(0)
                if j % 2 and coeff:
                    observed[j] += odd_sign * (1 if coeff > 0 else -1) * odd_delta
                elif j % 2 == 0 and dpoly[j]:
                    observed[j] += even_sign * (1 if dpoly[j] > 0 else -1) * even_delta
            ahat = from_moments(hpoly, observed, len(coords))
            dhat = from_moments(dpoly, observed, len(coords))
            assert abs(ahat - estimate) <= ea
            assert abs(dhat - defect) <= ed
            upper = dhat + ed
            assert 0 <= upper < 1 and 4 * ea * ea < 1 - upper
            assert nearest_integer(ahat) == 2
            checks["robust_noise_corners"] += 1

    # The nonlinear refinement also works with the cheaper OLD envelope.
    # Here m=2 uses moments only through degree6, instead of degree10 for D.
    m = 2
    rpoly = majority_r(m)
    hpoly = add([F(1, 2)], scale(rpoly, F(1, 2)))
    epoly = [F(0)] * (2 * m + 3)
    for j in range(m + 2):
        epoly[2 * j] = F(comb(m + 1, j) * (-1) ** j)
    mu = moments(coords, len(epoly) - 1)
    estimate = from_moments(hpoly, mu, len(coords))
    envelope = from_moments(epoly, mu, len(coords))
    assert envelope < 1
    assert nonlinear_bound_holds(abs(estimate - 2), envelope)
    assert sum(map(abs, epoly[1:])) == 2 ** (m + 1) - 1
    norm = sum(map(abs, rpoly))
    odd_delta, even_delta = F(1, 2 ** 16), F(1, 2 ** 20)
    ea = len(coords) * norm * odd_delta / 2
    ee = len(coords) * (2 ** (m + 1) - 1) * even_delta
    for odd_sign in (-1, 1):
        for even_sign in (-1, 1):
            observed = list(mu)
            for j in range(1, len(observed)):
                if j % 2:
                    coefficient = hpoly[j]
                    observed[j] += odd_sign * (1 if coefficient > 0 else -1) * odd_delta
                else:
                    coefficient = epoly[j]
                    observed[j] += even_sign * (1 if coefficient > 0 else -1) * even_delta
            ahat = from_moments(hpoly, observed, len(coords))
            ehat = from_moments(epoly, observed, len(coords))
            assert abs(ahat - estimate) <= ea and abs(ehat - envelope) <= ee
            upper = ehat + ee
            assert 0 <= upper < 1 and 4 * ea * ea < 1 - upper
            assert nearest_integer(ahat) == 2
            checks["robust_noise_corners"] += 1
    cheap_envelope_result = dict(m=m, estimator_degree=2 * m + 1,
        envelope_degree=2 * m + 2, unused_squared_defect_degree=4 * m + 2,
        envelope=record(envelope), estimate=record(estimate),
        first_moment_family_error=record(odd_delta),
        second_moment_family_error=record(even_delta))

    # The previous round's explicit near-endpoint example, both possible
    # signs of its small supplied coordinate.  Test all moment-error corners.
    near_endpoint_results = []
    for sigma in (-1, 1):
        count, denominator = 1024, 2 ** 110
        coords = [sigma * F(1, 2 ** 40)]
        coords += [(-1 if j % 3 == 0 else 1) * (1 - F(j, denominator))
                   for j in range(1, count)]
        mu = moments(coords, 2)
        estimate = count * (1 + mu[1]) / 2
        defect = count * (1 - mu[2])
        truth = 683 if sigma > 0 else 682
        assert sum(z > 0 for z in coords) == truth
        assert estimate == 682 + F(1, 2) + sigma * F(1, 2 ** 41) - F(86955, denominator)
        assert 1 - defect > (1 - F(1, 2 ** 10)) * F(1, 2 ** 80)
        assert nonlinear_bound_holds(abs(estimate - truth), defect)
        odd_delta, even_delta = F(1, 2 ** 51), F(1, 2 ** 94)
        ea, ed = count * odd_delta / 2, count * even_delta
        worst_margin = F(1)
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                mu1hat, mu2hat = mu[1] + s1 * odd_delta, mu[2] + s2 * even_delta
                ahat = count * (1 + mu1hat) / 2
                dhat = count * (1 - mu2hat)
                upper = dhat + ed
                margin = 1 - upper - 4 * ea * ea
                assert 0 <= upper < 1 and margin > 0
                assert nearest_integer(ahat) == truth
                worst_margin = min(worst_margin, margin)
                checks["robust_noise_corners"] += 1
        near_endpoint_results.append(dict(sigma=sigma, count=count, truth=truth,
            estimator_degree=1, residual_degree=2,
            exact_defect_slack=record(1 - defect),
            first_moment_error=record(odd_delta),
            second_moment_error=record(even_delta),
            aggregate_estimator_error_budget=record(ea),
            aggregate_residual_error_budget=record(ed),
            worst_robust_test_slack=record(worst_margin)))

    # A sign-correct polynomial may overshoot.  Its squared residual V is
    # nonnegative and permits |A-K| <= sqrt(C V)/2 without |R| <= 1.
    # This uses the supplied 1024-point support from the preceding round.
    coords = [(-1 if j < 341 else 1) * F(2049 + j, 4096) for j in range(1024)]
    count, gamma = len(coords), F(1, 2)
    legendre_results = []
    for k in range(8):
        rpoly = legendre_r(gamma, k)
        rs = [evaluate(rpoly, z) for z in coords]
        eps = F(1, 3) ** (k + 1)
        assert eps < F(1, 2)
        assert all(r * z > 0 for r, z in zip(rs, coords))
        assert all(abs((1 + r) / 2 - int(z > 0)) <= eps
                   for r, z in zip(rs, coords))
        estimate = sum(((1 + r) / 2 for r in rs), F(0))
        v = sum(((1 - r * r) ** 2 for r in rs), F(0))
        error = abs(estimate - 683)
        assert 4 * error * error <= count * v
        certified = count * v < 1
        if certified:
            assert nearest_integer(estimate) == 683
        if k == 5:
            qpoly = add([F(1)], scale(multiply(rpoly, rpoly), -1))
            vpoly = multiply(qpoly, qpoly)
            mu = moments(coords, len(vpoly) - 1)
            assert from_moments(vpoly, mu, count) == v
            checks["moment_identities"] += 1
            assert certified and not (count * eps < F(1, 2))
        legendre_results.append(dict(k=k, estimator_degree=2 * k + 1,
            squared_residual_degree=4 * (2 * k + 1),
            uniform_total_error=record(count * eps),
            c_times_squared_residual=record(count * v),
            actual_error=record(error), residual_certifies=certified,
            uniform_half_unit_certifies=count * eps < F(1, 2),
            overshooting_values=sum(abs(r) > 1 for r in rs)))
        checks["legendre_residual"] += 1

    # A zero residual alone cannot prove that R approximates the right sign.
    coords = [F(1), F(1)]
    rs = [-z for z in coords]
    assert sum((1 - r * r for r in rs), F(0)) == 0
    assert sum(((1 + r) / 2 for r in rs), F(0)) == 0
    assert sum(z > 0 for z in coords) == 2
    checks["sign_counterexamples"] += 1

    results = dict(scope="Fixed supplied rational supports; abstract finite-count mathematics only.",
        python=platform.python_version(), checks=checks,
        total_checks=sum(checks.values()),
        elapsed_seconds_display=time.perf_counter() - started,
        two_point_example=two_point_result,
        cheap_envelope_example=cheap_envelope_result,
        near_endpoint_examples=near_endpoint_results,
        legendre_tradeoff=legendre_results,
        caveats=[
            "Finite checks validate the implementation; the continuum guarantees are proved separately.",
            "Sign correctness is an independent hypothesis; a small residual does not establish it.",
            "The majority squared residual costs moments through degree 4m+2, versus 2m+2 for the earlier envelope.",
            "The nonlinear precision refinement also applies to the old envelope at unchanged moment degree 2m+2.",
            "Legendre degree11 uses residual moments through degree44; uniform exact rounding already works at degree13.",
            "Observed residuals do not improve the worst-gap uniform theorem without additional information.",
            "Moment acquisition and required precision are charged separately; no hidden-coordinate evaluator is supplied."
        ])
    path = Path(__file__).with_name("results.json")
    path.write_text(json.dumps(results, indent=2) + "\n")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(json.dumps(dict(total_checks=results["total_checks"], checks=checks,
        elapsed_seconds_display=results["elapsed_seconds_display"],
        results_file=str(path.resolve()), results_sha256=digest,
        two_point_residual=float(F(two_point_result["residual"]["exact"]))
        ), indent=2))


if __name__ == "__main__":
    main()
