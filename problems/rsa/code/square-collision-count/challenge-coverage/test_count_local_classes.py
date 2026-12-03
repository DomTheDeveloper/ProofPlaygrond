import unittest

from count_local_classes import aggregate_bounds, class_count, progression, progression_size


class LocalClassTests(unittest.TestCase):
    def test_full_and_partial_progression_periods(self):
        # Both prime pairs satisfy the documented historical generation rule.
        for p, q in ((17, 23), (17, 29)):
            n = p*q
            exact = (2*p-1)*(2*q-1)
            residue, stride = progression(n)
            self.assertEqual(exact % stride, residue)
            prime_list = (5, 7)
            period = 35
            classes = class_count(n, 5)*class_count(n, 7)
            squares = {ell: {d*d % ell for d in range(ell)} for ell in prime_list}

            def passes(c):
                # Here c = 4n+1-2S and the discriminant S²-4n must be square.
                for ell in prime_list:
                    s = (4*n+1-c)*pow(2, -1, ell) % ell
                    if (s*s-4*n) % ell not in squares[ell]:
                        return False
                return True

            self.assertTrue(passes(exact))
            for offset in (-4, 0, 1, 113):
                lo = exact+offset
                for span in (0, stride-1, stride*6, stride*34, stride*35-1, stride*80+13):
                    hi = lo+span
                    candidates = [c for c in range(lo, hi+1) if c % stride == residue]
                    actual = sum(passes(c) for c in candidates)
                    positions = progression_size(lo, hi, residue, stride)
                    self.assertEqual(positions, len(candidates))
                    lower, upper = aggregate_bounds(positions, period, classes)
                    self.assertLessEqual(lower, actual)
                    self.assertLessEqual(actual, upper)
                    if positions % period == 0:
                        self.assertEqual(lower, actual)
                        self.assertEqual(actual, upper)


if __name__ == "__main__":
    unittest.main()
