"""Exact one-square-root recognition on the stated arithmetic family."""
import json
from math import gcd, isqrt
from pathlib import Path


def split(n):
    """Return verified factors when the low residue structure is recognized."""
    if n < 3 or n % 2 == 0:
        return None
    value = n + 1
    radix = value & -value
    word, offset = divmod(value // radix, radix)
    root = isqrt(offset * offset + 4 * word)
    if root * root != offset * offset + 4 * word or (root-offset) % 2:
        return None
    x = (root-offset)//2
    left = radix*x + 1
    right = radix*(x+offset)-1
    if left > 1 and right > 1 and left*right == n:
        return left, right
    return None


def extension_power(trace, exponent, modulus):
    """Power of z in (Z/modulus Z)[z]/(z^2-trace*z+1)."""
    def multiply(x, y):
        a,b=x
        c,d=y
        return (a*c-b*d) % modulus, (a*d+b*c+trace*b*d) % modulus
    product = (1,0)
    power = (0,1)
    while exponent:
        if exponent & 1:
            product = multiply(product,power)
        power = multiply(power,power)
        exponent >>= 1
    return product


def check_case(path):
    data = json.loads(path.read_text())
    p,q,n = (int(data[k]) for k in ('p','q','n'))
    x = int(data['x'])
    h = data['h']
    radix = 1 << h
    offset = int(data.get('c',1))
    assert 1 <= offset < radix and offset%2 == 1
    assert p == radix*x+1 and q == radix*(x+offset)-1
    assert p*q == n and split(n) == (p,q)
    # These two independently verifiable order witnesses certify primality.
    assert radix > isqrt(p) and (p-1)%radix == 0
    assert pow(data['proth_base'],(p-1)//2,p) == p-1
    assert radix-1 > isqrt(q) and (q+1)%radix == 0
    t = data['lucas_trace']
    assert gcd(t*t-4,q) == 1
    assert extension_power(t,(q+1)//2,q) == (q-1,0)
    return {'case': path.stem,'factor_bits': [p.bit_length(),q.bit_length()],
            'product_bits': n.bit_length(),'gap_bits': (q-p).bit_length(),
            'radius_bits': isqrt(isqrt(n)).bit_length(),
            'shared_high_bits': h if offset==1 else ((offset-1) & -(offset-1)).bit_length()-1,
            'left_witness': data['proth_base'],'right_trace':t}


def main():
    folder=Path(__file__).resolve().parent
    for k in range(2,7):
        radix=1<<k
        for offset in range(1,radix,2):
            for x in range(1,radix):
                p,q=radix*x+1,radix*(x+offset)-1
                assert split(p*q)==(p,q)
    controls=json.loads((folder/'controls.json').read_text())
    ordinary=[x for x in controls if x['family'] != 'structured' and int(x['n']).bit_length()==2048]
    result={'certified':[check_case(folder/name) for name in
                         ('upper_word.json','upper_word_far.json')],
            'ordinary_2048_recovered':sum(split(int(row['n'])) is not None for row in ordinary),
            'ordinary_2048_tested':len(ordinary)}
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
