"""End-to-end checks for cubic square classes, false-row isolation and exact box counts."""

from math import gcd, isqrt
from random import Random

from sympy import primerange

from boxing import intersect_box
from certificates import CharacterWheel, SquareClass, match_class
from cubic_relation_fixture import complete_by_offsets, complete_class_five, verify_cubic


def audit_records():
    verify_cubic()
    n = 511919
    tags = [SquareClass(5, 6400, 36), SquareClass(17, 6238, 20), SquareClass(85, 12879, 9)]
    for length, allowed in ((1, 32), (2, 16), (3, 16)):
        wheel = CharacterWheel(n, tags[:length])
        count = sum(wheel.accepts(x) for x in range(170) if gcd(x, 170) == 1)
        assert count == allowed
    wheel = CharacterWheel(n, tags)
    for left in range(1, 300):
        assert wheel.count(left, left + 299) == sum(wheel.accepts(x) for x in range(left, left+300))
    # The first lone tag and the second lone tag retain different odd rows.
    assert CharacterWheel(n, tags[:1]).count(262,269) > 0
    assert CharacterWheel(n, tags[1:2]).count(262,269) > 0
    assert intersect_box(n, 262, 269, character_wheel=wheel)["preexcluded"]
    assert intersect_box(n, 269, 274, character_wheel=wheel)["factors"] == [271]
    assert match_class(n, tags[0], SquareClass(5, 2373, 2)) == 271
    assert complete_by_offsets() == complete_class_five() == (271,1889)
    assert match_class(n, tags[0], tags[0]) is None
    try:
        SquareClass(5,6401,36).verify(n)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted invalid square")
    print("verified square records, rank, exact interval counts and cross-source gcd")


def random_rows():
    n = 1673130187
    candidates = list(primerange(3, isqrt(n) + 1))
    rng = Random(77)
    counts = [len(candidates)]
    for _ in range(13):
        d = 1 + rng.randrange(n)*n
        candidates = [r for r in candidates if pow(d, (r-1)//2, r) == 1]
        counts.append(len(candidates))
    assert candidates == [38011] and n % candidates[0] == 0
    print("enumerated random probe counts", counts, "factor", candidates[0])


if __name__ == "__main__":
    audit_records()
    random_rows()
