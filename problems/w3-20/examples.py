"""Scan the original Lean coloring and test both one-site extensions."""
from collections import Counter
from pathlib import Path
import re


def red_positions():
    source = (Path(__file__).parent / "lean/FormalConjectures/GreensOpenProblems"
              / "Green14FastKernel20.lean").read_text()
    array = source.split("private def colors20 : Array Bool :=", 1)[1].split("#[", 1)[1].split("]", 1)[0]
    bits = re.findall(r"\b(true|false)\b", array)
    assert len(bits) == 388
    return {i for i, bit in enumerate(bits, 1) if bit == "false"}


def progressions(n, length):
    for difference in range(1, (n-1)//(length-1) + 1):
        for first in range(1, n-(length-1)*difference + 1):
            yield range(first, first + length*difference, difference)


if __name__ == "__main__":
    red = red_positions()
    for length, expected in [(3, 37442), (20, 3770)]:
        counts = Counter(sum(v in red for v in window) for window in progressions(388, length))
        assert sum(counts.values()) == expected
        assert counts[3 if length == 3 else 0] == 0
        print(length, "terms; red-count distribution:", dict(sorted(counts.items())))
        red_at_389 = red | {389} if length == 3 else red
        witnesses = [r for r in progressions(389, length) if r[-1] == 389
                     and all((v in red_at_389) == (length == 3) for v in r)]
        assert witnesses
        print("extension failures:", len(witnesses),
              "example (start, difference):", (witnesses[0].start, witnesses[0].step))
