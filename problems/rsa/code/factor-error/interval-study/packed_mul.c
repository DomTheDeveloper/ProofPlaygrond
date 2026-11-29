/* Optional GMP accelerator for multiplying packed, nonnegative coefficients.
   Inputs and the zero-initialized output buffer are little-endian bytes. */
#include <gmp.h>
#include <stddef.h>

int packed_mul(const unsigned char *a, size_t na, const unsigned char *b, size_t nb,
               unsigned char *out, size_t capacity) {
    mpz_t x, y;
    mpz_inits(x, y, NULL);
    mpz_import(x, na, -1, 1, 0, 0, a);
    mpz_import(y, nb, -1, 1, 0, 0, b);
    mpz_mul(x, x, y);
    int ok = (mpz_sizeinbase(x, 2) + 7) / 8 <= capacity;
    if (ok) mpz_export(out, NULL, -1, 1, 0, 0, x);
    mpz_clears(x, y, NULL);
    return ok;
}
