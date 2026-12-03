from itertools import islice
from math import isqrt
import unittest

from certify_midpoint_prefix import prefix_survivors
from count_local_classes import odd_primes_from_five, progression


class PrefixCertificateTests(unittest.TestCase):
    def test_against_direct_enumeration(self):
        primes = list(islice(odd_primes_from_five(), 12))
        for n in (11*23, 17*29, 47*59):
            start = isqrt(n-1)+1
            r, stride = progression(n)
            for length in (0, 1, 23, 1099):
                for selected in ([], primes[:3], primes):
                    squares = [{i*i % l for i in range(l)} for l in selected]
                    exact = sum((4*n+1-4*a)%stride == r and all(
                        (a*a-n)%l in sq for l, sq in zip(selected, squares)
                    ) for a in range(start, start+length))
                    self.assertEqual(prefix_survivors(n, length, selected, use_generator=True)[1], exact)
                    all_centers = sum(all((a*a-n)%l in sq for l,sq in zip(selected, squares))
                                      for a in range(start,start+length))
                    self.assertEqual(prefix_survivors(n, length, selected)[1], all_centers)


if __name__ == "__main__":
    unittest.main()
