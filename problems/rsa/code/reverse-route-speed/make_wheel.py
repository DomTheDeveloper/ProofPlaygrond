"""Regenerate the fixed residue table, by Dom the Developer.

The table enumerates small modular arithmetic only; no factor inputs.
"""
import hashlib


def build_wheel(modulus=128):
    if modulus < 2 or modulus & (modulus - 1) or modulus > 128:
        raise ValueError('Use a power-of-two modulus from 2 through 128')
    square = {x * x % modulus for x in range(modulus)}
    tables = []
    for target in range(modulus):
        if target % 2 == 0:
            tables.append(None)
            continue
        good = [((x * x - target) % modulus) in square for x in range(modulus)]
        offset = [0] * modulus
        next_good = 3 * modulus
        for x in range(2 * modulus - 1, -1, -1):
            if good[x % modulus]:
                next_good = x
            if x < modulus:
                offset[x] = next_good - x
        assert max(offset) < modulus
        jumps = bytes(1 + offset[(x + 1) % modulus] for x in range(modulus))
        tables.append((bytes(offset), jumps))
    return tuple(tables)


def flat_table():
    return tuple(row for row in build_wheel(128) if row is not None)


if __name__ == '__main__':
    from factor_pair import _TABLES
    table = flat_table()
    assert table == _TABLES
    data = b''.join(a + b for a, b in table)
    print('Verified bytes:', len(data))
    print('SHA-256:', hashlib.sha256(data).hexdigest())
