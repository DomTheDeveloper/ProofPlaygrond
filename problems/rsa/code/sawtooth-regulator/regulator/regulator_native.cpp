// Fixed-size blocks of exact convergent matrices, with outward-rounded GMP bounds.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <string>

namespace {
using Word = unsigned long;
static_assert(sizeof(Word) == 8, "this backend requires LP64");
struct Matrix {
    Word a = 1, b = 0, c = 0, d = 1;
};
struct Pair {
    mpz_class current = 1, previous = 0;
    void apply(const Matrix& m) {
        mpz_class next = m.a * current + m.b * previous;
        previous = m.c * current + m.d * previous;
        current.swap(next);
    }
    void shift(Word bits, bool upper) {
        for (mpz_ptr v : {current.get_mpz_t(), previous.get_mpz_t()}) {
            if (upper) mpz_cdiv_q_2exp(v, v, bits);
            else mpz_fdiv_q_2exp(v, v, bits);
        }
    }
};
}

// sqrt_floor is exact (computed by Python's isqrt). Return 1 on budget exhaustion.
extern "C" int pell_numerator(Word n, Word sqrt_floor, Word budget, Word bits,
                              Word* period, Word* exponent, Word* central_norm, char* out, size_t capacity) {
    if (!out || !period || !exponent || !central_norm || n % 4 != 3 || bits < 32 ||
        sqrt_floor == 0 || n / sqrt_floor < sqrt_floor ||
        n / (sqrt_floor+1) >= sqrt_floor+1)
        return 2;
    try {
        Word p = 0, q = 1, digit = sqrt_floor, shift = 0, midpoint_step = 0;
        Pair lo, hi;
        Matrix m;
        auto flush = [&]() {
            lo.apply(m);
            hi.apply(m);
            Word size = mpz_sizeinbase(hi.current.get_mpz_t(), 2);
            if (size > bits) {
                Word drop = size - bits;
                if (drop > std::numeric_limits<Word>::max()-shift) return false;
                lo.shift(drop, false);
                hi.shift(drop, true);
                shift += drop;
            }
            m = Matrix{};
            return true;
        };
        for (Word i = 0; i < budget; ++i) {
            // Both entries in the top row dominate the corresponding bottom entries
            // after the first step, and a >= b from the identity onward.
            constexpr Word limit = Word(1) << 60;
            if (m.a > (limit - std::max(m.c, m.d)) / digit && !flush()) return 2;
            m = {digit*m.a + m.c, digit*m.b + m.d, m.a, m.b};
            p = digit*q - p;              // p <= sqrt_floor
            q = (n - p*p) / q;
            digit = (sqrt_floor+p) / q;
            if (q == 1) {
                if (!midpoint_step || (i+1)%2 || (i+1)/2 != midpoint_step || !flush()) return 2;
                std::string result = lo.current.get_str(16) + " " + hi.current.get_str(16);
                if (result.size() >= capacity) return 2;
                std::memcpy(out, result.c_str(), result.size()+1);
                *period = i+1;
                *exponent = shift;
                return 0;
            }
            if (!midpoint_step && 2*p == digit*q) {
                midpoint_step = i+1;
                *central_norm = q;
            }
        }
        return 1;
    } catch (...) {
        return 2;
    }
}
