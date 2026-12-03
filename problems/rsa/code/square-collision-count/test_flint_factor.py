import unittest
from math import isqrt
from unittest.mock import patch

from collision_count import (
    BlockBudgetExceeded, count_odd_semiprime, count_odd_semiprime_flint_factor, main,
)


class FactorAndBoundsTests(unittest.TestCase):
    def test_full_factorization(self):
        for p, q in ((3, 5), (97, 1009), (65537, 2147483647)):
            self.assertEqual(count_odd_semiprime_flint_factor(p*q), (2*p-1)*(2*q-1))
        for n in (2, 13, 49, 97, 3*5*7, 5**2*7):
            with self.subTest(n=n), self.assertRaises(ValueError):
                count_odd_semiprime_flint_factor(n)

    def test_every_reported_interval_contains_actual_count(self):
        for p in (59, 73, 79, 103):
            for q in (293, 409, 601, 1013):
                n = p*q
                exact = (2*p-1)*(2*q-1)
                for steps in (0, 1, 7):
                    with self.assertRaises(BlockBudgetExceeded) as caught:
                        count_odd_semiprime(n, max_block_size=1, fermat_steps=steps)
                    error = caught.exception
                    self.assertEqual(error.checked_through, 49)
                    self.assertEqual(error.lower_count, max(0, 4*n+1 - 2*(51+n//51)))
                    self.assertEqual(error.upper_count, 4*n+1 - 4*(isqrt(n)+1+steps))
                    self.assertLessEqual(error.lower_count, exact)
                    self.assertLessEqual(exact, error.upper_count)

    def test_cli_separates_unbounded_factoring_options(self):
        import io
        from contextlib import redirect_stderr, redirect_stdout

        with patch("sys.argv", ["count", "77", "--method", "flint-factor"]):
            output = io.StringIO()
            with redirect_stdout(output):
                main()
            self.assertEqual(output.getvalue().strip(), "273")
        for option in (["--max-block-size", "16"], ["--fermat-steps", "0"], ["--show-interval"]):
            with patch("sys.argv", ["count", "77", "--method", "flint-factor", *option]):
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
                    main()
                self.assertEqual(caught.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
