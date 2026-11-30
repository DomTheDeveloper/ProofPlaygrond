"""Replay finite examples of the bound and its digit-window assertion with Python 3."""
from itertools import product


def value(word, base):
    result = 0
    for digit in word:
        result = base * result + digit
    return result


def digits_little_endian(number, base):
    digits = []
    while number:
        number, digit = divmod(number, base)
        digits.append(digit)
    return digits


def check(base, exponent, blocks):
    word = sum((period * count for period, count in blocks), ())
    if not word or word[0] == 0:
        return 0, 0
    root = value(word, base)
    digits = digits_little_endian(root**exponent, base)
    width = exponent * max(len(period) for period, _ in blocks) + 1
    s = windows = 0
    for period, count in reversed(blocks):
        length = s + len(period) * count
        h = base**len(period) - 1
        v = value(word[len(word)-s:], base)
        numerator = (h * v - base**s * value(period, base))**exponent
        assert 0 <= numerator <= h**exponent * base**(exponent * s)
        assert (h**exponent * root**exponent - numerator) % base**length == 0
        for j in range(exponent * s, length - width + 1):
            assert any(digit < base-1 for digit in digits[j:j+width])
            windows += 1
        z = sum(digit < base-1 for digit in digits[s:length])
        assert length <= exponent * s + width * z + width - 1
        s = length
    r = len(blocks)
    total = sum(digit < base-1 for digit in digits)
    assert len(word) <= (width * exponent**(r-1) * total
                         + (width-1) * ((exponent**r-1)//(exponent-1)))
    return 1, windows


def main():
    cases = windows = 0
    for base in (2, 3, 4, 7):
        periods = [(0,), (1,), (base-1,), (1, 0), (0, base-1), (base-1, 1, 0)]
        periods = tuple(dict.fromkeys(periods))
        for exponent in (2, 4, 6):
            for left, right in product(periods, repeat=2):
                for a, b in product((0, 1, 4, 13), (0, 1, 3, 11)):
                    c, w = check(base, exponent, ((left, a), (right, b)))
                    cases += c
                    windows += w
            for count in (6, 17, 45):
                blocks = (((1,), 1), ((1, 0), count), ((0,), 1),
                          ((0, base-1), count), ((1,), 2))
                c, w = check(base, exponent, blocks)
                cases += c
                windows += w
    print(f"{cases} canonical inputs with specified factorizations, {windows} digit windows checked.")


if __name__ == "__main__":
    main()
