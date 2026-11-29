"""Bit-stream solver for nested missing-digit addition, plus exhaustive small checks.

Rows are most-significant first. An integer is a printed digit. Hole(i) is a
separate blank at level i. Multidigit numerals use canonical leading digits.
The search oracle at the bottom of the file evaluates whole integers directly.
"""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from random import Random


@dataclass(frozen=True)
class Hole:
    level: int


class Addition:
    start = ("carry", frozenset({0}))

    @staticmethod
    def accept(state):
        return state[0] == "carry" and 0 in state[1]

    @staticmethod
    def step(state, token):
        digits, radix_bit, last, leading = token
        x, y, z = digits
        if state[0] == "carry":
            candidates = {(out, carry) for out in (0, 1) for carry in state[1]}
            order = (0, 0, 0)
            nonzero = (False, False, False)
        else:
            _, candidates, order, nonzero = state
        following = set()
        for out, residual in candidates:
            total = residual + x + y - z - out * radix_bit
            if total % 2 == 0:
                following.add((out, total // 2))
        order = tuple((bit > radix_bit) - (bit < radix_bit) if bit != radix_bit
                      else previous for bit, previous in zip(digits, order))
        nonzero = tuple(saw or bool(bit) for saw, bit in zip(nonzero, digits))
        if not last:
            return "bits", frozenset(following), order, nonzero
        valid = all(cmp < 0 for cmp in order) and all(
            not required or saw for required, saw in zip(leading, nonzero))
        carries = frozenset(out for out, residual in following if valid and residual == 0)
        return "carry", carries


class Project:
    def __init__(self, lower, level, outer):
        self.lower = lower
        self.level = level
        self.outer = outer
        self.cap = 1 if outer else 2
        self.start = frozenset({(lower.start, 1)})

    def accept(self, states):
        count = sum(weight for state, weight in states if self.lower.accept(state))
        return count > 0 if self.outer else count == 1

    def step(self, states, token):
        digits, radix_bit, last, leading = token
        choices = [(0, 1) if cell == Hole(self.level) else (cell,) for cell in digits]
        out = defaultdict(int)
        for bits in product(*choices):
            symbol = bits, radix_bit, last, leading
            for state, weight in states:
                next_state = self.lower.step(state, symbol)
                out[next_state] = min(self.cap, out[next_state] + weight)
        return frozenset(out.items())


def solve(base, depth, rows):
    """Decide the nested puzzle on three nonempty numeral rows in a variable base."""
    if base < 2 or depth < 1 or len(rows) != 3 or not all(rows):
        raise ValueError("expected a base of at least two and three nonempty rows")
    for row in rows:
        for cell in row:
            if isinstance(cell, Hole):
                if not 1 <= cell.level <= depth:
                    raise ValueError("hole level outside puzzle depth")
            elif type(cell) is not int or not 0 <= cell < base:
                raise ValueError("printed digit outside radix")
    machine = Addition()
    for level in range(1, depth + 1):
        machine = Project(machine, level, level == depth)
    state = machine.start
    width = base.bit_length()
    for j in range(max(map(len, rows))):
        column = tuple(row[-1-j] if j < len(row) else 0 for row in rows)
        leading = tuple(len(row) > 1 and j == len(row)-1 for row in rows)
        for bit in range(width):
            values = tuple(cell if isinstance(cell, Hole) else (cell >> bit) & 1
                           for cell in column)
            state = machine.step(state, (values, (base >> bit) & 1, bit+1 == width, leading))
    return machine.accept(state)


def exhaustive(base, depth, rows):
    """Independent quantifier recursion with whole-integer arithmetic at the leaves."""
    grid = [list(row) for row in rows]
    locations = {k: [(i, j) for i, row in enumerate(rows) for j, cell in enumerate(row)
                     if cell == Hole(k)] for k in range(1, depth+1)}

    def check(k):
        if k == 0:
            nums = []
            for row in grid:
                if len(row) > 1 and row[0] == 0:
                    return False
                number = 0
                for digit in row:
                    number = base*number+digit
                nums.append(number)
            return nums[0] + nums[1] == nums[2]
        hits = 0
        for digits in product(range(base), repeat=len(locations[k])):
            for (i, j), d in zip(locations[k], digits):
                grid[i][j] = d
            if check(k-1):
                hits += 1
                if k == depth:
                    return True
                if hits > 1:
                    return False
        return hits == 1
    return check(depth)


def self_test():
    count = 0
    for base in (2, 3, 5):
        for depth in (1, 2, 3, 4):
            cells = list(range(base)) + [Hole(i) for i in range(1, depth+1)]
            for trio in product(cells, repeat=3):
                rows = [[cell] for cell in trio]
                assert solve(base, depth, rows) == exhaustive(base, depth, rows), (base, depth, rows)
                count += 1
    rng = Random(20261128)
    for base in (2, 3, 5, 10):
        for depth in (2, 3):
            for _ in range(12):
                widths = [rng.choice((1, 2)) for _ in range(2)] + [rng.choice((2, 3))]
                rows = [[rng.randrange(base) for _ in range(w)] for w in widths]
                positions = [(i, j) for i, row in enumerate(rows) for j in range(len(row))]
                for k, (i, j) in enumerate(rng.sample(positions, 3)):
                    rows[i][j] = Hole(k % depth + 1)
                assert solve(base, depth, rows) == exhaustive(base, depth, rows), (base, depth, rows)
                count += 1
    assert solve(2, 3, [[Hole(3)], [Hole(2)], [Hole(1)]])
    return count


if __name__ == "__main__":
    print(f"{self_test()} cases agreed with direct enumeration.")
