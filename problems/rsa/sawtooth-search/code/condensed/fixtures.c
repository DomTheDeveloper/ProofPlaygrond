// Reproducible timing fixtures. Emits "product_bits smaller_prime larger_prime".
#include <stdio.h>
#include <gmp.h>
#include <string.h>

int main(int argc, char **argv) {
    int ordinary = argc == 2 && strcmp(argv[1], "--ordinary") == 0;
    if (argc != 1 && !ordinary) return 1;
    gmp_randstate_t state;
    gmp_randinit_mt(state);
    gmp_randseed_ui(state, ordinary ? 947 : 943);
    mpz_t p, q, n;
    mpz_inits(p, q, n, NULL);
    for (int bits = 256; bits <= 2048; bits *= 2) {
        for (int i = 0; i < 9; ++i) {
            mpz_urandomb(p, state, bits);
            mpz_setbit(p, bits-1);
            if (!ordinary) mpz_setbit(p, bits-2);
            mpz_nextprime(p, p);
            mpz_urandomb(q, state, bits);
            mpz_setbit(q, bits-1);
            if (!ordinary) mpz_setbit(q, bits-2);
            mpz_nextprime(q, q);
            mpz_mul(n, p, q);
            if (mpz_sizeinbase(n, 2) != (size_t)(2*bits) ||
                mpz_sizeinbase(q, 2) != (size_t)bits || mpz_sizeinbase(p, 2) != (size_t)bits) {
                --i;
                continue;
            }
            if (mpz_cmp(q, p) > 0) mpz_swap(p, q);
            if (mpz_cmp(q, p) == 0) return 1;
            gmp_printf("%d %Zd %Zd\n", 2*bits, q, p);
        }
    }
    mpz_clears(p, q, n, NULL);
    gmp_randclear(state);
    return 0;
}
