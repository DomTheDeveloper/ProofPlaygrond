"""Directed MPFR bounds on the smoothed real quadratic L-value kernel.

Requires Python 3 and a standard LP64 GMP build of MPFR version 4 or later
(64-bit Linux/macOS). No compiler or Python extension is required. Instances
reuse MPFR work buffers; use a separate instance per thread.
"""
from ctypes import (CDLL, POINTER, Structure, byref, c_char, c_char_p, c_int,
                    c_long, c_ulong, c_size_t, c_void_p, create_string_buffer,
                    sizeof)
from ctypes.util import find_library
from operator import index

NEAREST, UP, DOWN = 0, 2, 3


class _Value(Structure):
    # Standard installed MPFR/GMP public __mpfr_struct on LP64.
    _fields_ = [("precision", c_long), ("sign", c_int), ("exponent", c_long),
                ("limbs", c_void_p)]


def _load():
    if sizeof(c_long) != 8 or sizeof(c_void_p) != 8:
        raise RuntimeError("kernel.py requires a standard 64-bit LP64 MPFR build")
    path = find_library("mpfr")
    if path is None:
        raise RuntimeError("GNU MPFR version 4 or later is required")
    lib = CDLL(path)
    lib.mpfr_get_version.restype = c_char_p
    if int(lib.mpfr_get_version().split(b".", 1)[0]) < 4:
        raise RuntimeError("MPFR version 4 or later is required for negative-argument Ei")
    ptr = POINTER(_Value)
    signatures = {
        "init2": ([ptr, c_long], None),
        "clear": ([ptr], None),
        "set_prec": ([ptr, c_long], None),
        "set_ui": ([ptr, c_ulong, c_int], c_int),
        "set_str": ([ptr, c_char_p, c_int, c_int], c_int),
        "const_pi": ([ptr, c_int], c_int),
        "zero_p": ([ptr], c_int),
        "number_p": ([ptr], c_int),
        "get_str": ([POINTER(c_char), POINTER(c_long), c_int, c_size_t, ptr, c_int], c_void_p),
    }
    for name in ("sqrt", "neg", "eint", "erfc"):
        signatures[name] = ([ptr, ptr, c_int], c_int)
    for name in ("add", "mul", "div"):
        signatures[name] = ([ptr, ptr, ptr, c_int], c_int)
    for name in ("mul_ui", "div_ui"):
        signatures[name] = ([ptr, ptr, c_ulong, c_int], c_int)
    for name, (args, result) in signatures.items():
        function = getattr(lib, "mpfr_" + name)
        function.argtypes = args
        function.restype = result
    return lib


LIB = _load()


def _set_integer(target, n):
    if n.bit_length() <= 64:
        LIB.mpfr_set_ui(target, n, NEAREST)
    else:
        if LIB.mpfr_set_str(target, format(n, "x").encode("ascii"), 16, NEAREST):
            raise ValueError("Invalid integer")


class Kernel:
    """Return dyadic enclosures of w_D(x) at positive integer x.

    bounds(x) returns lo, hi in units of 2**(-scale_bits). Precision controls
    the intermediate widths. A smaller precision remains valid but can widen
    the returned enclosure. D and x are loaded as *exact* integers.
    """

    def __init__(self, D, prec_bits=128, scale_bits=64):
        D, prec_bits, scale_bits = index(D), index(prec_bits), index(scale_bits)
        if D <= 0 or prec_bits < 2 or scale_bits < 0:
            raise ValueError("D must be positive, prec_bits >= 2 and scale_bits >= 0")
        self.scale_bits = scale_bits
        self._values = []

        def allocate(precision=prec_bits):
            raw = _Value()
            pointer = byref(raw)
            LIB.mpfr_init2(pointer, precision)
            self._values.append(raw)
            return pointer

        conductor = allocate(max(prec_bits, D.bit_length()))
        _set_integer(conductor, D)
        self._c = [allocate(), allocate()]
        self._radical = [allocate(), allocate()]
        for c, radical, direction in zip(self._c, self._radical, (DOWN, UP)):
            LIB.mpfr_const_pi(c, direction)
            LIB.mpfr_div(c, c, conductor, direction)
            LIB.mpfr_sqrt(radical, conductor, direction)
        self._z, self._root, self._erfc = allocate(), allocate(), allocate()
        self._e1, self._kernel = allocate(), allocate()
        self._integer = allocate()
        self._integer_precision = prec_bits
        self._exponent = c_long()
        # Base 2 exports all significand bits. Allow the trailing NUL and sign.
        self._digits = create_string_buffer(prec_bits + 4)

    def close(self):
        while self._values:
            LIB.mpfr_clear(byref(self._values.pop()))

    def __del__(self):
        if getattr(self, "_values", None):
            self.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def _scaled(self, upward):
        if not LIB.mpfr_number_p(self._kernel):
            raise OverflowError("MPFR could not enclose a finite kernel at this exponent")
        if LIB.mpfr_zero_p(self._kernel):
            return 0
        LIB.mpfr_get_str(self._digits, byref(self._exponent), 2, 0, self._kernel, NEAREST)
        digits = self._digits.value
        mantissa = int(digits, 2)
        # The kernel is nonnegative. MPFR's binary output with n=0 is exact.
        shift = self._exponent.value + self.scale_bits - len(digits)
        if shift >= 0:
            return mantissa << shift
        return -((-mantissa) >> -shift) if upward else mantissa >> -shift

    def bounds(self, x):
        if not self._values:
            raise RuntimeError("Kernel instance is closed")
        x = index(x)
        size = x.bit_length()
        if x <= 0:
            raise ValueError("x must be a positive integer")
        if size > 64:
            if size > self._integer_precision:
                LIB.mpfr_set_prec(self._integer, size)
                self._integer_precision = size
            _set_integer(self._integer, x)
            multiplier = self._integer
            multiply, divide = LIB.mpfr_mul, LIB.mpfr_div
        else:
            multiplier = x
            multiply, divide = LIB.mpfr_mul_ui, LIB.mpfr_div_ui

        ends = []
        for c, rad, direction, opposite in zip(reversed(self._c), self._radical,
                                                 (DOWN, UP), (UP, DOWN)):
            # erfc(sqrt(z)) and E1(z) are decreasing, so lower kernel endpoints
            # use an upper argument, and upper endpoints use a lower argument.
            multiply(self._z, c, multiplier, opposite)
            multiply(self._z, self._z, multiplier, opposite)
            LIB.mpfr_sqrt(self._root, self._z, opposite)
            LIB.mpfr_erfc(self._erfc, self._root, direction)
            LIB.mpfr_mul(self._kernel, self._erfc, rad, direction)
            divide(self._kernel, self._kernel, multiplier, direction)
            LIB.mpfr_neg(self._z, self._z, NEAREST)
            LIB.mpfr_eint(self._e1, self._z, opposite)
            LIB.mpfr_neg(self._e1, self._e1, NEAREST)
            LIB.mpfr_add(self._kernel, self._kernel, self._e1, direction)
            LIB.mpfr_div_ui(self._kernel, self._kernel, 2, direction)
            ends.append(self._scaled(direction == UP))
        return tuple(ends)


if __name__ == "__main__":
    # Intervals checked against independently computed high-precision digits.
    # The default module has no third-party Python dependencies.
    with Kernel(2668, 128, 64) as kernel:
        reference = {1: 514865109514376632148, 17: 18981479679142531186,
                     64: 27166432149097115}
        for x, lower in reference.items():
            lo, hi = kernel.bounds(x)
            assert (lo, hi) == (lower, lower + 1)
            print("x", x, "lower numerator", lo, "upper numerator", hi, "denominator", 2**64)
