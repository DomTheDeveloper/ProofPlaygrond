"""Finite checks of modular constancy; no factor search."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

def values(n, m, sigma, a, b, k):
    modulus = m ** k
    return [(a*n*pow(sigma+m*t, -1, modulus)+b*(sigma+m*t)) % modulus
            for t in range(m ** (k-1))]

def run():
    checked = constant_cases = primitive_checks = exceptional_constants = 0
    for m in (2, 3, 4, 5, 6, 7, 8, 9):
        for k in ((2, 3, 4) if m in (2, 3) else (2, 3)):
            modulus = m ** k
            for n in (5, 7, 11, 13, 17, 19, 23, 25, 35, 49):
                if gcd(n, m) != 1:
                    continue
                for sigma in range(1, m):
                    if gcd(sigma, m) != 1:
                        continue
                    points = [sigma+m*t for t in range(m ** (k-1))]
                    inverses = [n*pow(x, -1, modulus) % modulus for x in points]
                    for a in range(-m, m+1):
                        for b in range(-m, m+1):
                            first = (a*inverses[0]+b*points[0]) % modulus
                            observed = all((a*inv+b*x) % modulus == first for x,inv in zip(points,inverses))
                            predicted = (2*b) % (m ** (k-2)) == 0 and (b*sigma*(sigma+m)-a*n) % (m ** (k-1)) == 0
                            assert observed == predicted, (m,k,n,sigma,a,b)
                            checked += 1
                            constant_cases += observed
                            if k >= 3 and gcd(a,b) == 1 and (m > 2 or k >= 4):
                                primitive_checks += 1
                                assert not observed
                            if m == 2 and k == 3 and gcd(a,b) == 1:
                                assert observed == ((a*n+b) % 4 == 0)
                                exceptional_constants += observed
    square = values(35,3,1,1,2,2)
    cube = values(35,3,1,1,2,3)
    assert square == [1,1,1] and cube[:3] == [10,10,19]
    two_adic = values(3,2,1,1,1,3)
    assert two_adic == [4,4,4,4]
    even_checks = 0
    for a in range(-6,7):
        for b in range(-6,7):
            if gcd(a,b) != 1:
                continue
            assert len(set(values(5,6,1,a,b,3))) > 1
            even_checks += 1
    return {"status":"all_checks_passed", "coefficient_configurations":checked,
            "constant_configurations":constant_cases, "primitive_higher_stride_checks":primitive_checks,
            "exceptional_primitive_mod8_constants":exceptional_constants,
            "even_base_with_odd_factor_checks":even_checks, "max_modular_ring":729,
            "counterexample":{"N":35,"m":3,"sigma":1,"a":1,"b":2,"mod9_values":square,"mod27_values":cube},
            "necessary_oddness_example":{"N":3,"m":2,"a":1,"b":1,"mod8_values":two_adic},
            "source_sha256":sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__ == "__main__":
    result=run()
    Path(__file__).with_name("stride_audit.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
