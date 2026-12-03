import unittest
from collections import Counter
from math import gcd, prod

from flint import fmpz_mod_poly_ctx

from collision_count import BlockBudgetExceeded, _batch_gcd, count_odd_semiprime


class CollisionCountTests(unittest.TestCase):
    def test_literal_counts(self):
        primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                  53, 59, 67, 71, 79, 103, 107)
        for pos, p in enumerate(primes):
            for q in primes[pos + 1:]:
                n = p * q
                with self.subTest(n=n):
                    frequencies = Counter(x * x % n for x in range(n))
                    literal = sum(v * v for v in frequencies.values())
                    self.assertEqual(count_odd_semiprime(n, fermat_steps=0), literal)

    def test_batches_against_direct_integer_products(self):
        for n in (77, 105, 1009 * 65537, 65537 * 524287):
            ring = fmpz_mod_poly_ctx(n)
            for side, done, width in ((3, 4, 8), (5, 300, 23), (64, 3, 4081)):
                with self.subTest(n=n, side=side):
                    product = prod(2 * i + 1 for i in range(done + 1, done + width + 1))
                    self.assertEqual(_batch_gcd(n, ring, done, width, side), gcd(product, n))

    def test_medium_semiprimes(self):
        pairs = ((65537, 524287), (524287, 2147483647), (6700417, 2147483647))
        for p, q in pairs:
            with self.subTest(p=p):
                self.assertEqual(count_odd_semiprime(p*q, fermat_steps=0), (2*p-1)*(2*q-1))

    def test_bounded_budget(self):
        # Sides 1, 2 and 3 cover 14 odd candidates (49 through 75).
        with self.assertRaises(BlockBudgetExceeded) as caught:
            count_odd_semiprime(79*103, max_block_size=3, fermat_steps=0)
        self.assertEqual(caught.exception.checked_through, 75)
        self.assertEqual(count_odd_semiprime(73*103, max_block_size=3, fermat_steps=0), 145*205)
        self.assertEqual(count_odd_semiprime(79*103, max_block_size=4, fermat_steps=0), 157*205)

    def test_midpoint_and_unbalanced_shortcuts(self):
        # 101*179 first has a square difference at midpoint 140, sixth trial from 135.
        with self.assertRaises(BlockBudgetExceeded):
            count_odd_semiprime(101*179, max_block_size=1, fermat_steps=5)
        self.assertEqual(count_odd_semiprime(101*179, max_block_size=1, fermat_steps=6),201*357)
        q = 2**521 - 1
        self.assertEqual(count_odd_semiprime(5*q, max_block_size=1), 9*(2*q-1))
        self.assertEqual(count_odd_semiprime(53*q, max_block_size=2, fermat_steps=0), 105*(2*q-1))

    def test_detected_out_of_domain_inputs(self):
        for n in (1, 2, 3, 5, 14, 16, 25, 29, 49, 77**2):
            with self.subTest(n=n), self.assertRaises(ValueError):
                count_odd_semiprime(n)
        with self.assertRaises(ValueError):
            count_odd_semiprime(77, max_block_size=0)
        with self.assertRaises(ValueError):
            count_odd_semiprime(77, fermat_steps=-1)


if __name__ == "__main__":
    unittest.main()
