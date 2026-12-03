import unittest
from itertools import combinations

from collision_interval import count_in_interval


class CollisionIntervalTests(unittest.TestCase):
    def test_both_endpoints_misses_and_trivial_factorizations(self):
        for p, q in combinations((3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43), 2):
            n = p*q
            c = (2*p-1)*(2*q-1)
            for lo, hi in ((c, c), (c, c+99), (c-16, c), (0, 4*n+1),
                           (c+1, c+8), (0, c-1), (1, 1)):
                with self.subTest(n=n, lower=lo, upper=hi):
                    self.assertEqual(count_in_interval(n, lo, hi), c if lo <= c <= hi else None)

    def test_bad_ranges(self):
        for n, lo, hi in ((15, -1, 0), (15, 4, 3), (1, 0, 1), (25, 2, 5)):
            with self.assertRaises(ValueError):
                count_in_interval(n, lo, hi)


if __name__ == "__main__":
    unittest.main()
