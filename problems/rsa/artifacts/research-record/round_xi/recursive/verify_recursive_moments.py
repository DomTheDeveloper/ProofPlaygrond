"""Bounded exact checks for a supplied integer-word grammar.

The program has no integer-factor input, target search, network access, or
command-line solver. Its large examples are explicitly constructed words.
"""

from dataclasses import dataclass
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import random
import time


@dataclass(frozen=True)
class Summary:
    length: int
    total: int
    moments: tuple


def powersums(n, degree):
    """sum(i**j for i in range(n)), via integer Newton coefficients."""
    stirling = [[0] * (degree + 1) for _ in range(degree + 1)]
    stirling[0][0] = 1
    for j in range(1, degree + 1):
        for k in range(1, j + 1):
            stirling[j][k] = stirling[j - 1][k - 1] + k * stirling[j - 1][k]
    factorials = [1]
    for k in range(1, degree + 1):
        factorials.append(factorials[-1] * k)
    return [sum(stirling[j][k] * factorials[k] * comb(n, k + 1)
                for k in range(j + 1)) for j in range(degree + 1)]


def independent_powersums(n, degree):
    """Independent telescoping-binomial recurrence, not Newton conversion."""
    out = []
    for j in range(degree + 1):
        numerator = n ** (j + 1) - sum(comb(j + 1, k) * out[k]
                                       for k in range(j))
        assert numerator % (j + 1) == 0
        out.append(numerator // (j + 1))
    return out


class MomentAlgebra:
    def __init__(self, degree):
        self.degree = degree
        self.keys = [(u, v) for u in range(degree + 1)
                     for v in range(degree + 1 - u)]
        self.position = {key: i for i, key in enumerate(self.keys)}
        self.choose = [[comb(u, a) for a in range(u + 1)]
                       for u in range(degree + 1)]

    def at(self, summary, u, v):
        return summary.moments[self.position[u, v]]

    def scalar_powers(self, value):
        out = [1]
        for _ in range(self.degree):
            out.append(out[-1] * value)
        return out

    def empty(self):
        return Summary(0, 0, (0,) * len(self.keys))

    def letter(self, value):
        return Summary(1, value, tuple(int(u == 0 and v == 0)
                                       for u, v in self.keys))

    def concat(self, left, right):
        length_powers = self.scalar_powers(left.length)
        total_powers = self.scalar_powers(left.total)
        values = []
        for u, v in self.keys:
            value = self.at(left, u, v)
            for a in range(u + 1):
                for b in range(v + 1):
                    value += (self.choose[u][a] * self.choose[v][b]
                              * length_powers[u - a] * total_powers[v - b]
                              * self.at(right, a, b))
            values.append(value)
        return Summary(left.length + right.length, left.total + right.total,
                       tuple(values))

    def repeat(self, word, count):
        assert count >= 0
        sums = powersums(count, self.degree)
        length_powers = self.scalar_powers(word.length)
        total_powers = self.scalar_powers(word.total)
        values = []
        for u, v in self.keys:
            value = 0
            for a in range(u + 1):
                for b in range(v + 1):
                    value += (self.choose[u][a] * self.choose[v][b]
                              * length_powers[u - a] * total_powers[v - b]
                              * self.at(word, a, b) * sums[u + v - a - b])
            values.append(value)
        return Summary(count * word.length, count * word.total, tuple(values))

    def affine(self, word, alpha, beta):
        # If increments become alpha*a_i+beta, prefix sums become
        # alpha*S_i+beta*i. Total moment degree is preserved.
        alpha_powers = self.scalar_powers(alpha)
        beta_powers = self.scalar_powers(beta)
        values = []
        for u, v in self.keys:
            values.append(sum(self.choose[v][j] * alpha_powers[j] * beta_powers[v-j]
                              * self.at(word, u + v - j, j)
                              for j in range(v + 1)))
        return Summary(word.length, alpha * word.total + beta * word.length,
                       tuple(values))

    def literal(self, values):
        prefix = 0
        moments = [0] * len(self.keys)
        for i, value in enumerate(values):
            for j, (u, v) in enumerate(self.keys):
                moments[j] += i**u * prefix**v
            prefix += value
        return Summary(len(values), prefix, tuple(moments))

    def weighted_profile(self, summary, a, q, u, v):
        assert u + v <= self.degree
        return sum(self.choose[u][j] * a ** (u - j) * self.choose[v][k]
                   * q ** (v - k) * (-1)**k * self.at(summary, j, k)
                   for j in range(u + 1) for k in range(v + 1))


class Grammar:
    def __init__(self, degree):
        self.alg = MomentAlgebra(degree)
        self.nodes = []
        self.summaries = []

    def add(self, kind, *args):
        if kind == 'letter':
            result = self.alg.letter(args[0])
        elif kind == 'concat':
            result = self.alg.concat(*(self.summaries[i] for i in args))
        elif kind == 'repeat':
            result = self.alg.repeat(self.summaries[args[0]], args[1])
        elif kind == 'affine':
            result = self.alg.affine(self.summaries[args[0]], args[1], args[2])
        else:
            raise ValueError(kind)
        index = len(self.nodes)
        self.nodes.append((kind, args))
        self.summaries.append(result)
        return index

    def expand(self, index):
        kind, args = self.nodes[index]
        if kind == 'letter':
            return [args[0]]
        if kind == 'concat':
            return self.expand(args[0]) + self.expand(args[1])
        if kind == 'repeat':
            return self.expand(args[0]) * args[1]
        return [args[1] * value + args[2] for value in self.expand(args[0])]

    def prefix(self, index, length):
        summary = self.summaries[index]
        assert 0 <= length <= summary.length
        if length == 0:
            return self.alg.empty()
        if length == summary.length:
            return summary
        kind, args = self.nodes[index]
        if kind == 'concat':
            left = self.summaries[args[0]]
            if length <= left.length:
                return self.prefix(args[0], length)
            return self.alg.concat(left, self.prefix(args[1], length - left.length))
        if kind == 'repeat':
            child = self.summaries[args[0]]
            quotient, remainder = divmod(length, child.length)
            return self.alg.concat(self.alg.repeat(child, quotient),
                                   self.prefix(args[0], remainder))
        if kind == 'affine':
            return self.alg.affine(self.prefix(args[0], length), args[1], args[2])
        raise AssertionError('a proper nonempty prefix of one letter is impossible')


def main():
    started = time.perf_counter()
    rng = random.Random(20261202)
    counts = {'powersum_exact_checks': 0, 'literal_node_summaries': 0,
              'literal_prefix_queries': 0, 'weighted_interval_queries': 0,
              'large_independent_moment_checks': 0,
              'large_prefix_closed_form_checks': 0, 'exposed_vertex_checks': 0}
    for n in range(36):
        actual = powersums(n, 10)
        alternate = independent_powersums(n, 10)
        for j in range(11):
            assert actual[j] == alternate[j] == sum(i**j for i in range(n))
            counts['powersum_exact_checks'] += 1

    for case in range(60):
        degree = case % 5
        grammar = Grammar(degree)
        for value in [-3, -1, 0, 1, 2, 4]:
            grammar.add('letter', value)
        for _ in range(30):
            child = rng.randrange(len(grammar.nodes))
            operation = rng.choice(['concat', 'repeat', 'affine'])
            if operation == 'concat':
                other = rng.randrange(len(grammar.nodes))
                if grammar.summaries[child].length + grammar.summaries[other].length > 256:
                    continue
                grammar.add('concat', child, other)
            elif operation == 'repeat':
                repetitions = rng.randrange(6)
                if repetitions * grammar.summaries[child].length > 256:
                    continue
                grammar.add('repeat', child, repetitions)
            else:
                grammar.add('affine', child, rng.randrange(-2, 3), rng.randrange(-3, 4))
        for index, summary in enumerate(grammar.summaries):
            literal = grammar.expand(index)
            assert summary == grammar.alg.literal(literal)
            counts['literal_node_summaries'] += 1
            for length in sorted({0, len(literal), len(literal)//2, len(literal)//3}):
                assert grammar.prefix(index, length) == grammar.alg.literal(literal[:length])
                counts['literal_prefix_queries'] += 1
            if degree:
                lo = len(literal) // 3
                hi = 2 * len(literal) // 3
                u = rng.randrange(degree + 1)
                v = rng.randrange(degree + 1 - u)
                a, q = 7, -5
                got = (grammar.alg.weighted_profile(grammar.prefix(index, hi), a, q, u, v)
                       - grammar.alg.weighted_profile(grammar.prefix(index, lo), a, q, u, v))
                prefix, expected = 0, 0
                for i, increment in enumerate(literal):
                    if lo <= i < hi:
                        expected += (a+i)**u * (q-prefix)**v
                    prefix += increment
                assert got == expected
                counts['weighted_interval_queries'] += 1

    examples = []
    degree = 4
    # A full domain of 2^160+23 positions, described by one binary repeat.
    grammar = Grammar(degree)
    root = grammar.add('repeat', grammar.add('letter', 1), 2**160 + 23)
    n = grammar.summaries[root].length
    independent = independent_powersums(n, degree)
    for u, v in grammar.alg.keys:
        assert grammar.alg.at(grammar.summaries[root], u, v) == independent[u+v]
        counts['large_independent_moment_checks'] += 1
    examples.append({'kind': 'constant_increments', 'nodes': len(grammar.nodes),
                     'length': str(n), 'length_bits': n.bit_length(),
                     'all_moments_checked_independently': True})

    # Odd increments have the quadratic prefix path S_i=i^2.
    grammar = Grammar(degree)
    root = grammar.add('letter', 1)
    for depth in range(96):
        shifted = grammar.add('affine', root, 1, 2**(depth+1))
        root = grammar.add('concat', root, shifted)
    n = grammar.summaries[root].length
    independent = independent_powersums(n, 2*degree)
    assert grammar.summaries[root].total == n*n
    for u, v in grammar.alg.keys:
        assert grammar.alg.at(grammar.summaries[root], u, v) == independent[u+2*v]
        counts['large_independent_moment_checks'] += 1
    for prefix_length in [1, 2**31+7, 2**80+2**17+1, n-1]:
        summary = grammar.prefix(root, prefix_length)
        independent = independent_powersums(prefix_length, 2*degree)
        assert summary.total == prefix_length**2
        for u, v in grammar.alg.keys:
            assert grammar.alg.at(summary, u, v) == independent[u+2*v]
            counts['large_prefix_closed_form_checks'] += 1
    examples.append({'kind': 'odd_increments', 'nodes': len(grammar.nodes),
                     'length': str(n), 'length_bits': n.bit_length(),
                     'all_moments_checked_independently': True,
                     'prefix_queries_checked': 4})

    # Nonperiodic binary Thue-Morse word, built by concatenation/complement.
    grammar = Grammar(degree)
    root = grammar.add('letter', 0)
    for _ in range(80):
        complement = grammar.add('affine', root, -1, 1)
        root = grammar.add('concat', root, complement)
    n = grammar.summaries[root].length
    assert grammar.summaries[root].total == n//2
    independent = independent_powersums(n, degree)
    for u in range(degree+1):
        assert grammar.alg.at(grammar.summaries[root], u, 0) == independent[u]
        counts['large_independent_moment_checks'] += 1
    # Prouhet cancellation: for u+1<80, sum i^u*S_i = (sum i^(u+1))/2.
    for u in range(degree):
        assert 2*grammar.alg.at(grammar.summaries[root], u, 1) == independent[u+1]
        counts['large_independent_moment_checks'] += 1
    examples.append({'kind': 'thue_morse', 'nodes': len(grammar.nodes),
                     'length': str(n), 'length_bits': n.bit_length(),
                     'checked_moments': 'all pure position moments and first prefix-power moments',
                     'all_moments_checked_independently': False})

    # Every lifted point (i,i,i^2) is exposed by z-2*i*x.
    for n in range(2, 33):
        for i in range(n):
            values = [j*j-2*i*j for j in range(n)]
            assert values[i] == min(values) and values.count(values[i]) == 1
            counts['exposed_vertex_checks'] += 1

    result = {'status': 'all assertions passed',
              'scope': 'supplied finite integer-word grammars and constructed huge words',
              'counts': counts, 'large_examples': examples,
              'max_total_moment_degree': degree,
              'large_domains_enumerated': False,
              'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'elapsed_seconds': round(time.perf_counter()-started, 6),
              'not_established': 'a public-input constructor or floor-semantic certificate for general arithmetic profiles'}
    output = Path(__file__).with_name('recursive_moment_results.json')
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
