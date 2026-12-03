import unittest
from collections import Counter
from itertools import combinations

from collision_rows import count_rows, estimate_odd_semiprime


class CollisionRowsTests(unittest.TestCase):
    def test_all_moduli_through_1024(self):
        for n in range(1, 1025):
            histogram = Counter(x*x % n for x in range(n))
            with self.subTest(n=n):
                self.assertEqual(count_rows(n), sum(size*size for size in histogram.values()))

    def test_tolerance_bound_and_small_factor_endpoint(self):
        for p, q in combinations((3, 5, 7, 11, 13, 17, 19, 23, 29, 31), 2):
            n = p * q
            exact = count_rows(n)
            for k in (1, p-1, p, q, 4*n):
                estimate = estimate_odd_semiprime(n, k)
                with self.subTest(n=n, k=k):
                    self.assertGreaterEqual(estimate, exact)
                    self.assertLess(k*(estimate-exact), exact)
                    self.assertEqual(estimate, 4*n if k < p else exact)

    def test_high_powers_of_two(self):
        self.assertEqual(count_rows(1 << 4095), 4095 << 4095)
        self.assertEqual(count_rows(45 << 1024), (1024 << 1024) * 189)

    def test_invalid_parameters(self):
        for n in (0, -2):
            with self.assertRaises(ValueError):
                count_rows(n)
        for n, k in ((15, 0), (15, -1), (9, 2), (25, 1), (20, 2)):
            with self.assertRaises(ValueError):
                estimate_odd_semiprime(n, k)


if __name__ == "__main__":
    unittest.main()
