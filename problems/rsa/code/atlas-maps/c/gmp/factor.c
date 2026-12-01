/* atlas_factor: a GMP-backed C port of the classical factoring portfolio.
 *
 * Mirrors the deterministic/classical stages of factor_portfolio.py:
 *   trial division (to 199) -> even -> perfect square -> Fermat prefix ->
 *   Lehman -> Pollard p-1 -> Williams p+1 -> Brent's rho.
 * Every returned pair is a proper integer split checked by exact
 * multiplication (verified_pair); no primality is asserted and an exhausted
 * budget means "unknown", never prime or unfactorable. The residue, progression,
 * missing-sum and HH/cover sieves remain in the Python reference for now; this
 * is the first increment of the C conversion, cross-checked against it.
 *
 * Build: make   (cc -O2 -o atlasfactor_gmp factor.c -lgmp)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

typedef struct {
    unsigned long fermat_steps;
    unsigned long lehman_multipliers;
    unsigned long lehman_squares;
    unsigned long pminus1_bound;
    unsigned long pplus1_bound;
    unsigned long rho_steps;
    unsigned long rho_restarts;
} budgets_t;

/* Return 1 and set lo<=hi to a proper split of n iff 1<d<n and d|n, n/d>1. */
static int verified_pair(const mpz_t n, const mpz_t d, mpz_t lo, mpz_t hi) {
    if (mpz_cmp_ui(d, 1) <= 0 || mpz_cmp(d, n) >= 0) return 0;
    mpz_t q, r; mpz_init(q); mpz_init(r);
    mpz_tdiv_qr(q, r, n, d);
    int ok = 0;
    if (mpz_sgn(r) == 0 && mpz_cmp_ui(q, 1) > 0) {
        if (mpz_cmp(d, q) <= 0) { mpz_set(lo, d); mpz_set(hi, q); }
        else { mpz_set(lo, q); mpz_set(hi, d); }
        ok = 1;
    }
    mpz_clear(q); mpz_clear(r);
    return ok;
}

/* ceil(sqrt(x)) into rop; returns whether x was a perfect square. */
static int ceil_sqrt(mpz_t rop, const mpz_t x) {
    mpz_t sq; mpz_init(sq);
    mpz_sqrt(rop, x);
    mpz_mul(sq, rop, rop);
    int exact = (mpz_cmp(sq, x) == 0);
    if (!exact) mpz_add_ui(rop, rop, 1);
    mpz_clear(sq);
    return exact;
}

static int trial_small(const mpz_t n, mpz_t lo, mpz_t hi) {
    static const unsigned p[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
        59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,
        151,157,163,167,173,179,181,191,193,197,199};
    mpz_t d; mpz_init(d);
    for (size_t i = 0; i < sizeof(p)/sizeof(p[0]); i++) {
        if (mpz_divisible_ui_p(n, p[i])) {
            mpz_set_ui(d, p[i]);
            if (verified_pair(n, d, lo, hi)) { mpz_clear(d); return 1; }
        }
    }
    mpz_clear(d);
    return 0;
}

static int fermat_prefix(const mpz_t n, unsigned long steps, mpz_t lo, mpz_t hi) {
    mpz_t a, delta, d, t; mpz_init(a); mpz_init(delta); mpz_init(d); mpz_init(t);
    ceil_sqrt(a, n);
    mpz_mul(delta, a, a); mpz_sub(delta, delta, n);       /* a*a - n >= 0 */
    int found = 0;
    for (unsigned long i = 0; i < steps && !found; i++) {
        if (mpz_perfect_square_p(delta)) {
            mpz_sqrt(d, delta);
            mpz_sub(t, a, d);                              /* candidate factor a-d */
            if (verified_pair(n, t, lo, hi)) found = 1;
        }
        if (!found) {
            mpz_mul_ui(t, a, 2); mpz_add_ui(t, t, 1);     /* delta += 2a+1 */
            mpz_add(delta, delta, t);
            mpz_add_ui(a, a, 1);
        }
    }
    mpz_clear(a); mpz_clear(delta); mpz_clear(d); mpz_clear(t);
    return found;
}

/* Lehman: b^2 = a^2 - 4kN over multipliers k, windowed by the 6th root of N. */
static int lehman(const mpz_t n, unsigned long max_mult, unsigned long max_sq,
                  mpz_t lo, mpz_t hi) {
    if (!max_mult || !max_sq) return 0;
    mpz_t r6, fourkn, a, delta, b, t, g;
    mpz_init(r6); mpz_init(fourkn); mpz_init(a); mpz_init(delta);
    mpz_init(b); mpz_init(t); mpz_init(g);
    mpz_root(r6, n, 6);                                   /* floor(N^(1/6)) */
    unsigned long squares = 0;
    int found = 0;
    for (unsigned long k = 1; k <= max_mult && !found; k++) {
        mpz_mul_ui(fourkn, n, 4UL * k);
        ceil_sqrt(a, fourkn);
        unsigned long isk = (unsigned long)/*floor sqrt k*/0; {
            /* integer sqrt of k */
            unsigned long x = k, y = (k+1)/2;
            if (k >= 1) { while (y < x) { x = y; y = (x + k/x)/2; } isk = x; }
        }
        if (isk == 0) isk = 1;
        /* width = floor(N^(1/6) / (4*floor(sqrt k))) + 1 */
        mpz_tdiv_q_ui(t, r6, 4UL * isk);
        unsigned long width = mpz_fits_ulong_p(t) ? mpz_get_ui(t) : 0; /* huge->cap below */
        unsigned long steps = width + 1;
        for (unsigned long s = 0; s <= steps && !found; s++) {
            if (squares >= max_sq) { goto done; }
            mpz_mul(delta, a, a); mpz_sub(delta, delta, fourkn);  /* >= 0 */
            mpz_sqrt(b, delta);
            squares++;
            mpz_mul(t, b, b);
            if (mpz_cmp(t, delta) == 0) {
                mpz_add(g, a, b); mpz_gcd(g, g, n);
                if (verified_pair(n, g, lo, hi)) { found = 1; break; }
                mpz_sub(g, a, b); mpz_gcd(g, g, n);
                if (verified_pair(n, g, lo, hi)) { found = 1; break; }
            }
            mpz_add_ui(a, a, 1);
        }
    }
done:
    mpz_clear(r6); mpz_clear(fourkn); mpz_clear(a); mpz_clear(delta);
    mpz_clear(b); mpz_clear(t); mpz_clear(g);
    return found;
}

/* Build (prime, prime_power<=bound) plan into arrays; returns count. */
static unsigned long prime_power_plan(unsigned long bound,
                                      unsigned long **primes_out,
                                      unsigned long **powers_out) {
    if (bound < 2) { *primes_out = NULL; *powers_out = NULL; return 0; }
    char *sieve = calloc(bound + 1, 1);
    for (unsigned long i = 2; i * i <= bound; i++)
        if (!sieve[i]) for (unsigned long j = i*i; j <= bound; j += i) sieve[j] = 1;
    unsigned long count = 0;
    for (unsigned long i = 2; i <= bound; i++) if (!sieve[i]) count++;
    unsigned long *pr = malloc(count * sizeof(unsigned long));
    unsigned long *pw = malloc(count * sizeof(unsigned long));
    unsigned long idx = 0;
    for (unsigned long p = 2; p <= bound; p++) {
        if (sieve[p]) continue;
        unsigned long e = p;
        while (e <= bound / p) e *= p;
        pr[idx] = p; pw[idx] = e; idx++;
    }
    free(sieve);
    *primes_out = pr; *powers_out = pw;
    return count;
}

static int pollard_pm1(const mpz_t n, unsigned long bound, mpz_t lo, mpz_t hi) {
    if (bound < 2) return 0;
    unsigned long *pr, *pw, cnt = prime_power_plan(bound, &pr, &pw);
    if (!cnt) { return 0; }
    static const unsigned long bases[] = {2, 3};
    mpz_t a, d, am1; mpz_init(a); mpz_init(d); mpz_init(am1);
    int found = 0;
    for (int bi = 0; bi < 2 && !found; bi++) {
        mpz_set_ui(a, bases[bi]); mpz_mod(a, a, n);
        mpz_gcd(d, a, n);
        if (verified_pair(n, d, lo, hi)) { found = 1; break; }
        for (unsigned long i = 0; i < cnt && !found; i++) {
            mpz_powm_ui(a, a, pw[i], n);
            mpz_sub_ui(am1, a, 1); mpz_gcd(d, am1, n);
            if (verified_pair(n, d, lo, hi)) { found = 1; break; }
            if (mpz_cmp(d, n) == 0) break;   /* saturated; a fresh base may differ */
        }
    }
    mpz_clear(a); mpz_clear(d); mpz_clear(am1);
    free(pr); free(pw);
    return found;
}

static int williams_pp1(const mpz_t n, unsigned long bound, mpz_t lo, mpz_t hi) {
    if (bound < 2) return 0;
    unsigned long *pr, *pw, cnt = prime_power_plan(bound, &pr, &pw);
    if (!cnt) return 0;
    static const unsigned long seeds[] = {5, 7, 9};
    mpz_t x, e, d, xm2; mpz_init(x); mpz_init(e); mpz_init(d); mpz_init(xm2);
    int found = 0;
    for (int si = 0; si < 3 && !found; si++) {
        mpz_set_ui(x, seeds[si]); mpz_mod(x, x, n);
        for (unsigned long i = 0; i < cnt && !found; i++) {
            mpz_set_ui(e, pw[i]);
            /* compute V_{pw[i]}(current x) with x as the Lucas parameter;
             * the seed is the big running value x, so use an mpz-seed ladder. */
            {
                mpz_t v0, v1, t; mpz_init(v0); mpz_init(v1); mpz_init(t);
                mpz_set_ui(v0, 2); mpz_mod(v0, v0, n);
                mpz_set(v1, x);
                size_t bits = mpz_sizeinbase(e, 2);
                for (size_t b = bits; b-- > 0; ) {
                    if (mpz_tstbit(e, b)) {
                        mpz_mul(t, v0, v1); mpz_sub(t, t, x); mpz_mod(v0, t, n);
                        mpz_mul(t, v1, v1); mpz_sub_ui(t, t, 2); mpz_mod(v1, t, n);
                    } else {
                        mpz_mul(t, v0, v1); mpz_sub(t, t, x); mpz_mod(v1, t, n);
                        mpz_mul(t, v0, v0); mpz_sub_ui(t, t, 2); mpz_mod(v0, t, n);
                    }
                }
                mpz_set(x, v0);
                mpz_clear(v0); mpz_clear(v1); mpz_clear(t);
            }
            mpz_sub_ui(xm2, x, 2); mpz_gcd(d, xm2, n);
            if (verified_pair(n, d, lo, hi)) { found = 1; break; }
            if (mpz_cmp(d, n) == 0) break;   /* saturated seed */
        }
    }
    mpz_clear(x); mpz_clear(e); mpz_clear(d); mpz_clear(xm2);
    free(pr); free(pw);
    return found;
}

/* Brent's rho. The pair is unique for a semiprime, so the exact walk/seed is
 * irrelevant to the result; we use a reproducible seed derived from N. */
static int brent_rho(const mpz_t n, unsigned long max_steps, unsigned long max_restarts,
                     mpz_t lo, mpz_t hi) {
    if (!max_steps || !max_restarts) return 0;
    mpz_t x, y, ys, c, d, q, t, diff;
    mpz_init(x); mpz_init(y); mpz_init(ys); mpz_init(c);
    mpz_init(d); mpz_init(q); mpz_init(t); mpz_init(diff);
    unsigned long steps = 0;
    int found = 0;
    gmp_randstate_t rs; gmp_randinit_default(rs);
    unsigned long seed = mpz_fdiv_ui(n, 1000000007UL) ^ 0x5A17UL;
    gmp_randseed_ui(rs, seed);
    for (unsigned long attempt = 0; attempt < max_restarts && !found && steps < max_steps; attempt++) {
        mpz_urandomm(y, rs, n); if (mpz_sgn(y)==0) mpz_set_ui(y,2);
        mpz_urandomm(c, rs, n); if (mpz_sgn(c)==0) mpz_set_ui(c,1);
        unsigned long r = 1; mpz_set_ui(d, 1);
        unsigned long quota = (max_steps - steps) / (max_restarts - attempt);
        if (quota == 0) quota = max_steps - steps;
        unsigned long used = 0;
        while (mpz_cmp_ui(d, 1) == 0 && used < quota && steps < max_steps) {
            mpz_set(x, y);
            for (unsigned long i = 0; i < r && used < quota && steps < max_steps; i++) {
                mpz_mul(t, y, y); mpz_add(t, t, c); mpz_mod(y, t, n);
                steps++; used++;
            }
            unsigned long k = 0;
            while (k < r && mpz_cmp_ui(d, 1) == 0 && used < quota && steps < max_steps) {
                mpz_set(ys, y);
                mpz_set_ui(q, 1);
                unsigned long batch = 64, cnt = 0;
                for (; cnt < batch && k + cnt < r && used < quota && steps < max_steps; cnt++) {
                    mpz_mul(t, y, y); mpz_add(t, t, c); mpz_mod(y, t, n);
                    mpz_sub(diff, x, y); mpz_abs(diff, diff);
                    mpz_mul(t, q, diff); mpz_mod(q, t, n);
                    steps++; used++;
                }
                mpz_gcd(d, q, n);
                k += cnt;
                if (mpz_cmp(d, n) == 0) {
                    mpz_set_ui(d, 1);
                    for (unsigned long j = 0; j < cnt && steps < max_steps; j++) {
                        mpz_mul(t, ys, ys); mpz_add(t, t, c); mpz_mod(ys, t, n);
                        mpz_sub(diff, x, ys); mpz_abs(diff, diff);
                        mpz_gcd(d, diff, n);
                        if (mpz_cmp_ui(d, 1) > 0) break;
                    }
                    if (mpz_cmp_ui(d, 1) == 0) mpz_set(d, n);
                }
            }
            r *= 2;
        }
        if (verified_pair(n, d, lo, hi)) found = 1;
    }
    gmp_randclear(rs);
    mpz_clear(x); mpz_clear(y); mpz_clear(ys); mpz_clear(c);
    mpz_clear(d); mpz_clear(q); mpz_clear(t); mpz_clear(diff);
    return found;
}

/* Returns method name; sets lo,hi. status "factored" or "unknown". */
static const char *factor_integer(const mpz_t n, const budgets_t *b,
                                  mpz_t lo, mpz_t hi) {
    mpz_t root; mpz_init(root);
    if (mpz_even_p(n) && mpz_cmp_ui(n, 2) > 0) {
        mpz_set_ui(lo, 2); mpz_tdiv_q_ui(hi, n, 2); mpz_clear(root); return "even";
    }
    if (mpz_perfect_square_p(n)) {
        mpz_sqrt(root, n);
        if (mpz_cmp_ui(root, 1) > 0) { mpz_set(lo, root); mpz_set(hi, root); mpz_clear(root); return "perfect_square"; }
    }
    mpz_clear(root);
    if (trial_small(n, lo, hi)) return "small_divisor";
    if (fermat_prefix(n, b->fermat_steps, lo, hi)) return "fermat_prefix";
    if (lehman(n, b->lehman_multipliers, b->lehman_squares, lo, hi)) return "lehman";
    if (pollard_pm1(n, b->pminus1_bound, lo, hi)) return "pollard_pminus1";
    if (williams_pp1(n, b->pplus1_bound, lo, hi)) return "williams_pplus1";
    if (brent_rho(n, b->rho_steps, b->rho_restarts, lo, hi)) return "brent_rho";
    return NULL;
}

static void usage(const char *prog) {
    fprintf(stderr,
        "usage: %s N [--fermat S] [--lehman-mult M] [--lehman-sq Z]\n"
        "          [--pm1 B] [--pp1 B] [--rho-steps R] [--rho-restarts K]\n", prog);
}

int main(int argc, char **argv) {
    if (argc < 2) { usage(argv[0]); return 2; }
    budgets_t b = {16, 0, 0, 1000, 0, 50000, 4};  /* defaults mirror factor_portfolio */
    mpz_t n; mpz_init(n);
    if (mpz_set_str(n, argv[1], 10) != 0 || mpz_cmp_ui(n, 2) < 0) {
        fprintf(stderr, "error: N must be an integer >= 2\n"); mpz_clear(n); return 2;
    }
    for (int i = 2; i + 1 < argc; i += 2) {
        unsigned long v = strtoul(argv[i+1], NULL, 10);
        if (!strcmp(argv[i], "--fermat")) b.fermat_steps = v;
        else if (!strcmp(argv[i], "--lehman-mult")) b.lehman_multipliers = v;
        else if (!strcmp(argv[i], "--lehman-sq")) b.lehman_squares = v;
        else if (!strcmp(argv[i], "--pm1")) b.pminus1_bound = v;
        else if (!strcmp(argv[i], "--pp1")) b.pplus1_bound = v;
        else if (!strcmp(argv[i], "--rho-steps")) b.rho_steps = v;
        else if (!strcmp(argv[i], "--rho-restarts")) b.rho_restarts = v;
        else { usage(argv[0]); mpz_clear(n); return 2; }
    }
    mpz_t lo, hi; mpz_init(lo); mpz_init(hi);
    const char *method = factor_integer(n, &b, lo, hi);
    if (method) {
        gmp_printf("{\"status\":\"factored\",\"method\":\"%s\",\"factors\":[%Zd,%Zd]}\n",
                   method, lo, hi);
    } else {
        printf("{\"status\":\"unknown\",\"method\":null,\"factors\":null}\n");
    }
    mpz_clear(n); mpz_clear(lo); mpz_clear(hi);
    return 0;
}
