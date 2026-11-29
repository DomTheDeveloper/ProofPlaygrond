"""Sparse two-word experiment over GF(512). Field elements use low-degree-first bits."""
from functools import lru_cache

Q = 512
MODULUS = 0x211
MONOMIALS = (1, 2, 4, 8, 3, 5, 9, 6, 10)
MASKS = tuple(sum((int(z & monomial == monomial) << i)
                  for i, monomial in enumerate(MONOMIALS)) for z in range(16))


def multiply(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & Q:
            a ^= MODULUS
    return value


# The interpolation needs millions of field products. Each table entry fits
# in nine bits; a single shared table keeps the replay practical.
PRODUCT = tuple(tuple(multiply(a, b) for b in range(Q)) for a in range(Q))


def inverse(a):
    if not a:
        raise ZeroDivisionError("zero field element")
    return PRODUCT[a].index(1)


def evaluate(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = PRODUCT[value][x] ^ coefficient
    return value


def coefficients(word, degree):
    if word < 0 or word.bit_length() > 9 * (degree + 1):
        raise ValueError("word does not fit the outer code")
    return [(word >> (9 * i)) & (Q - 1) for i in range(degree + 1)]


def signature(symbol, sign):
    return sum((((mask & symbol).bit_count() & 1) ^ sign) << i
               for i, mask in enumerate(MASKS))


@lru_cache(maxsize=1)
def correction_table():
    table = {}
    for symbol in range(Q):
        for sign in range(2):
            clean = signature(symbol, sign)
            for error in (0, *(1 << i for i in range(16))):
                observed = clean ^ error
                if observed in table:
                    raise ArithmeticError("radius-one decoding balls overlap")
                table[observed] = symbol
    return table


def make_replies(n, words, degree):
    """The generator sees both guessed words. Its output is the entire decoder input."""
    polynomials = [coefficients(word, degree) for word in words]
    rows = []
    for x in range(3 * degree + 2):
        which = 0 if (37 * x + 11) % Q < Q // 2 else 1
        symbol = evaluate(polynomials[which], x)
        sign = (n >> x) & 1
        rows.append(signature(symbol, sign) ^ (1 << ((7 * x + 3) % 16)))
    return rows


def solve(matrix):
    """Return a unique solution to a square augmented system; reject deficient rank."""
    size = len(matrix)
    for column in range(size):
        pivot = next((i for i in range(column, size) if matrix[i][column]), None)
        if pivot is None:
            raise ValueError(f"column {column} has no pivot")
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        row = matrix[column]
        scale = PRODUCT[inverse(row[column])]
        row[column:] = [scale[a] for a in row[column:]]
        for other in matrix[column + 1:]:
            if other[column]:
                scale = PRODUCT[other[column]]
                for j in range(column, size + 1):
                    other[j] ^= scale[row[j]]
    answer = [0] * size
    for i in reversed(range(size)):
        value = matrix[i][-1]
        for j in range(i + 1, size):
            value ^= PRODUCT[matrix[i][j]][answer[j]]
        answer[i] = value
    return answer


def recover_words(s, t, degree):
    """Extract roots of Y^2 + S Y + T by coefficient lifting when S(0) is nonzero."""
    if not s[0]:
        raise ValueError("this coefficient chart requires S(0) nonzero")
    scale = PRODUCT[inverse(s[0])]
    found = []
    for c in range(Q):
        if PRODUCT[c][c] ^ PRODUCT[c][s[0]] ^ t[0]:
            continue
        p = [c]
        for j in range(1, degree + 1):
            value = t[j]
            if j % 2 == 0:
                value ^= PRODUCT[p[j // 2]][p[j // 2]]
            for i in range(1, j + 1):
                value ^= PRODUCT[s[i]][p[j - i]]
            p.append(scale[value])
        product = [0] * (2 * degree + 1)
        for i, a in enumerate(p):
            for j, b in enumerate(p):
                product[i + j] ^= PRODUCT[a][b ^ s[j]]
        if product == t:
            found.append(sum(a << (9 * j) for j, a in enumerate(p)))
    return sorted(found)


def decode_replies(rows, degree):
    """Read observed replies and row indices only. No N, candidate, or label argument."""
    if len(rows) != 3 * degree + 2 or len(rows) > Q:
        raise ValueError("need 3d+2 distinct rows in the field")
    table = correction_table()
    matrix = []
    for x, received in enumerate(rows):
        symbol = table[received]
        powers = [1]
        for _ in range(2 * degree):
            powers.append(PRODUCT[powers[-1]][x])
        matrix.append([PRODUCT[symbol][a] for a in powers[:degree + 1]]
                      + powers + [PRODUCT[symbol][symbol]])
    result = solve(matrix)
    return len(result), recover_words(result[:degree + 1], result[degree + 1:], degree)
