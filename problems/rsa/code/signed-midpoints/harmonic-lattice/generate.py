"""Generate six fresh numeric test products with independently sampled prime candidates."""
import json
import secrets
from pathlib import Path
from sympy import isprime


def candidate_prime(bits):
    while True:
        value = secrets.randbits(bits) | (1 << (bits-1)) | 1
        if isprime(value):
            return value


def make_cases():
    products, answers = {}, {}
    while len(products) < 6:
        p, q = sorted((candidate_prime(1024), candidate_prime(1024)), reverse=True)
        if p == q or (p*q).bit_length() != 2048:
            continue
        key = f'fresh-{len(products)+1:02}'
        products[key] = str(p*q)
        answers[key] = [str(p), str(q)]
    return products, answers


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('new_directory', type=Path)
    directory = parser.parse_args().new_directory
    directory.mkdir(parents=True, exist_ok=False)
    for name, data in zip(['fresh-products', 'fresh-answers'], make_cases()):
        (directory/(name+'.json')).write_text(json.dumps(data, indent=2)+'\n')
