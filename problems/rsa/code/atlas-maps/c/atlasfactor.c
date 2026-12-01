/* atlasfactor -- a C port of the atlas factoring kernels for N < 2^63.
 *
 * The hot O(N^1/4) loops (Pollard rho, SQUFOF) in native 64-bit arithmetic with
 * Montgomery multiplication -- the practical speed ceiling for word-size inputs
 * without GMP. Montgomery reduction replaces the division in (a*b mod n) with a
 * multiply and a shift, which is the real "faster than naive C" lever for the
 * rho inner loop; hand assembly is unnecessary (GMP already ships per-CPU asm
 * for the bignum range this tool does not cover).
 *
 * Build:  cc -O2 -o atlasfactor atlasfactor.c
 * Use:    ./atlasfactor 10142789312725007
 *         ./atlasfactor --challenges ../challenges.txt
 *         ./atlasfactor --bench --samples 200
 *
 * Scope: N < 2^63 (word-size). Larger inputs (the balanced 128-256 bit atlas
 * challenges) need a bignum build; they are reported as skipped here.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

typedef unsigned __int128 u128;

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t isqrt64(uint64_t n) {
    if (n == 0) return 0;
    uint64_t x = (uint64_t)sqrtl((long double)n);
    while (x > 0 && x > n / x) x--;
    while ((x + 1) <= n / (x + 1)) x++;   /* (x+1)^2 <= n, overflow-safe */
    return x;
}

static uint64_t isqrt128(u128 n) {
    if (n == 0) return 0;
    uint64_t x = (uint64_t)sqrtl((long double)n);
    while ((u128)x * x > n) x--;
    while ((u128)(x + 1) * (x + 1) <= n) x++;
    return x;
}

static uint64_t sq_mask64;   /* bit i set iff i is a square mod 64 */
static void init_masks(void) {
    for (uint64_t x = 0; x < 64; x++) sq_mask64 |= (uint64_t)1 << (x * x % 64);
}
static int is_square64(uint64_t n, uint64_t *root) {
    /* cheap residue pre-filter before the integer sqrt */
    if (!((sq_mask64 >> (n & 63)) & 1)) return 0;
    uint64_t r = isqrt64(n);
    if (r * r == n) { *root = r; return 1; }
    return 0;
}

/* --- Montgomery arithmetic for odd modulus n < 2^63 --- */
typedef struct { uint64_t n, np, r1, r2; } Mont;

static uint64_t mont_ninv(uint64_t n) {   /* n^{-1} mod 2^64 (n odd), Newton */
    uint64_t x = n;
    for (int i = 0; i < 5; i++) x *= 2 - n * x;
    return x;
}

static Mont mont_init(uint64_t n) {
    Mont m;
    m.n = n;
    m.np = (uint64_t)(0 - mont_ninv(n));          /* -n^{-1} mod 2^64 */
    m.r1 = (uint64_t)((((u128)1 << 64) % n));     /* R mod n */
    m.r2 = (uint64_t)(((u128)m.r1 * m.r1) % n);   /* R^2 mod n */
    return m;
}

static uint64_t mont_redc(u128 t, const Mont *m) {
    uint64_t q = (uint64_t)t * m->np;
    u128 r = (t + (u128)q * m->n) >> 64;
    if (r >= m->n) r -= m->n;
    return (uint64_t)r;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, const Mont *m) {
    return mont_redc((u128)a * b, m);
}
static inline uint64_t mont_to(uint64_t a, const Mont *m) { return mont_mul(a, m->r2, m); }
static inline uint64_t mont_from(uint64_t a, const Mont *m) { return mont_redc((u128)a, m); }
static uint64_t mont_pow(uint64_t a, uint64_t e, const Mont *m) {
    uint64_t r = m->r1;   /* Montgomery representation of 1 */
    while (e) { if (e & 1) r = mont_mul(r, a, m); a = mont_mul(a, a, m); e >>= 1; }
    return r;
}

/* small-prime sieve for the p-1 / p+1 stage-1 exponents */
#define PSIEVE_MAX (1 << 20)
static unsigned char *small_sieve;
static void init_primes(void) {
    small_sieve = (unsigned char *)calloc(PSIEVE_MAX + 1, 1);
    for (int i = 2; i <= PSIEVE_MAX; i++) small_sieve[i] = 1;
    for (int i = 2; (long)i * i <= PSIEVE_MAX; i++)
        if (small_sieve[i])
            for (int j = i * i; j <= PSIEVE_MAX; j += i) small_sieve[j] = 0;
}

/* --- Miller-Rabin, deterministic for all n < 2^64 --- */
static uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t n) { return (uint64_t)((u128)a * b % n); }
static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t n) {
    uint64_t r = 1 % n; a %= n;
    while (e) { if (e & 1) r = mulmod64(r, a, n); a = mulmod64(a, a, n); e >>= 1; }
    return r;
}
static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    for (uint64_t p = 2; p < 40; p++) {
        if (n == p) return 1;
        if (n % p == 0) return 0;
    }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    uint64_t d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int composite = 1;
        for (int r = 1; r < s; r++) { x = mulmod64(x, x, n); if (x == n - 1) { composite = 0; break; } }
        if (composite) return 0;
    }
    return 1;
}

/* --- Pollard rho (Brent) with Montgomery multiplication --- */
static uint64_t rho(uint64_t n, long max_iters, long *iters_out) {
    if (!(n & 1)) return 2;
    Mont m = mont_init(n);
    long iters = 0;
    for (uint64_t c0 = 1; c0 < 20; c0 += 2) {
        uint64_t c = mont_to(c0 % n, &m);
        uint64_t y = mont_to(2 % n, &m), g = 1, q = mont_to(1 % n, &m);
        uint64_t x = 0, ys = 0;
        long r = 1, batch = 128;
        while (g == 1 && iters < max_iters) {
            x = y;
            for (long i = 0; i < r; i++) { y = mont_mul(y, y, &m) + c; if (y >= n) y -= n; }
            long k = 0;
            while (k < r && g == 1 && iters < max_iters) {
                ys = y;
                long lim = (r - k < batch) ? (r - k) : batch;
                for (long i = 0; i < lim; i++) {
                    y = mont_mul(y, y, &m) + c; if (y >= n) y -= n;
                    uint64_t d = (x > y) ? x - y : y - x;
                    q = mont_mul(q, d, &m);
                    iters++;
                }
                g = gcd64(q, n);   /* gcd on the Montgomery accumulator == gcd(product,n) */
                k += batch;
            }
            r <<= 1;
        }
        if (g == n) {
            for (long guard = 0; guard < (1L << 22); guard++) {
                ys = mont_mul(ys, ys, &m) + c; if (ys >= n) ys -= n;
                uint64_t d = (x > ys) ? x - ys : ys - x;
                g = gcd64(d, n);
                if (g > 1) break;
            }
        }
        if (g > 1 && g < n) { if (iters_out) *iters_out = iters; return g; }
        if (iters >= max_iters) break;
    }
    if (iters_out) *iters_out = iters;
    return 0;
}

/* --- SQUFOF (uint64/uint128), multiplier race --- */
static const uint64_t SQ_MULT[] = {1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155};
static uint64_t squfof(uint64_t n, long max_steps, long *steps_out) {
    if (!(n & 1)) return 2;
    uint64_t root;
    if (is_square64(n, &root)) return root;
    uint64_t s0 = isqrt64(n);
    long steps = 0, budget = max_steps;
    for (int mi = 0; mi < 16; mi++) {
        uint64_t k = SQ_MULT[mi];
        u128 D = (u128)k * n;
        uint64_t p0 = isqrt128(D);
        if ((u128)p0 * p0 == D) {
            uint64_t g = gcd64(p0, n);
            if (g > 1 && g < n) { if (steps_out) *steps_out = steps; return g; }
            continue;
        }
        int64_t qprev = 1, p = (int64_t)p0;
        int64_t q = (int64_t)(D - (u128)p0 * p0);
        if (q == 0) continue;
        long bound = (long)(3 * (2 * isqrt64(2 * s0)));
        int64_t r = -1;
        long i = 2, limit = bound;
        if (i + budget < limit) limit = i + budget;
        while (i < limit) {
            int64_t b = ((int64_t)p0 + p) / q;
            int64_t pn = b * q - p;
            int64_t qn = qprev + b * (p - pn);
            qprev = q; q = qn; p = pn;
            steps++; budget--;
            if (!(i & 1)) {
                uint64_t rr = isqrt64((uint64_t)q);
                if ((int64_t)rr * (int64_t)rr == q) { r = (int64_t)rr; break; }
            }
            i++;
        }
        if (r < 0) { if (budget <= 0) break; else continue; }
        int64_t b = ((int64_t)p0 - p) / r;
        p = b * r + p;
        int64_t pprev = p;
        qprev = r;
        q = (int64_t)((D - (u128)p * p) / (u128)qprev);
        for (long guard = 0; guard <= bound + 2; guard++) {
            int64_t bb = ((int64_t)p0 + p) / q;
            pprev = p;
            p = bb * q - p;
            int64_t qn = qprev + bb * (pprev - p);
            qprev = q; q = qn;
            if (p == pprev) break;
        }
        uint64_t g = gcd64((uint64_t)(qprev < 0 ? -qprev : qprev), n);
        if (g > 1 && g < n) { if (steps_out) *steps_out = steps; return g; }
        if (budget <= 0) break;
    }
    if (steps_out) *steps_out = steps;
    return 0;
}

/* --- Pollard p-1 (Montgomery, stage 1) --- */
static uint64_t pm1(uint64_t n, uint64_t b1) {
    if (!(n & 1)) return 2;
    Mont m = mont_init(n);
    uint64_t a = mont_to(2 % n, &m);
    if (b1 > PSIEVE_MAX) b1 = PSIEVE_MAX;
    for (uint64_t p = 2; p <= b1; p++) {
        if (!small_sieve[p]) continue;
        uint64_t pe = p;
        while (pe <= b1 / p) pe *= p;
        a = mont_pow(a, pe, &m);
    }
    uint64_t av = mont_from(a, &m);
    uint64_t g = gcd64((av + n - 1) % n, n);
    return (g > 1 && g < n) ? g : 0;
}

/* --- Williams p+1 (Lucas V-sequence, stage 1) --- */
static uint64_t lucasV(uint64_t P, uint64_t s, uint64_t n) {  /* V_s(P,1) mod n */
    uint64_t v0 = 2 % n, v1 = P % n, Pn = P % n, two = 2 % n;
    int hb = 63;
    while (hb > 0 && !((s >> hb) & 1)) hb--;
    for (int b = hb; b >= 0; b--) {
        if ((s >> b) & 1) {
            v0 = (mulmod64(v0, v1, n) + n - Pn) % n;
            v1 = (mulmod64(v1, v1, n) + n - two) % n;
        } else {
            v1 = (mulmod64(v0, v1, n) + n - Pn) % n;
            v0 = (mulmod64(v0, v0, n) + n - two) % n;
        }
    }
    return v0;
}
static uint64_t pp1(uint64_t n, uint64_t b1, uint64_t seed) {
    if (!(n & 1)) return 2;
    uint64_t v = seed % n;
    if (b1 > PSIEVE_MAX) b1 = PSIEVE_MAX;
    for (uint64_t p = 2; p <= b1; p++) {
        if (!small_sieve[p]) continue;
        uint64_t pe = p;
        while (pe <= b1 / p) pe *= p;
        v = lucasV(v, pe, n);      /* V_{k*pe}(P,1) = V_pe(V_k, 1) */
    }
    uint64_t g = gcd64((v + n - 2 % n) % n, n);
    return (g > 1 && g < n) ? g : 0;
}

/* --- Fermat near sqrt(N), with a cheap mod-64 square screen --- */
static uint64_t fermat(uint64_t n, long max_steps) {
    uint64_t a = isqrt64(n);
    if (a * a < n) a++;
    uint64_t n64 = n & 63;
    for (long s = 0; s < max_steps; s++, a++) {
        uint64_t r64 = ((a & 63) * (a & 63) + 64 - n64) & 63;
        if (!((sq_mask64 >> r64) & 1)) continue;
        u128 z = (u128)a * a - n;
        uint64_t r = isqrt128(z);
        if ((u128)r * r == z) { uint64_t g = a - r; if (g > 1 && g < n) return g; }
    }
    return 0;
}

/* --- Hart's one-line --- */
static uint64_t hart(uint64_t n, long max_k) {
    for (long k = 1; k <= max_k; k++) {
        u128 kn = (u128)k * n;
        uint64_t s = isqrt128(kn);
        if ((u128)s * s < kn) s++;
        u128 z = (u128)s * s - kn;
        uint64_t r = isqrt128(z);
        if ((u128)r * r == z) {
            uint64_t g = gcd64(s > r ? s - r : r - s, n);
            if (g > 1 && g < n) return g;
        }
    }
    return 0;
}

/* --- Lehman (trial-divide to cbrt first is handled by the dispatcher) --- */
static uint64_t lehman(uint64_t n, long max_k) {
    double cbrtn = cbrt((double)n);
    uint64_t sixth = (uint64_t)sqrt(cbrtn) + 1;
    for (long k = 1; k <= max_k; k++) {
        u128 fourkn = (u128)4 * k * n;
        uint64_t a = isqrt128(fourkn);
        if ((u128)a * a < fourkn) a++;
        uint64_t width = sixth / (4 * (uint64_t)(sqrt((double)k))) + 1;
        for (uint64_t j = 0; j <= width; j++, a++) {
            u128 z = (u128)a * a - fourkn;
            uint64_t r = isqrt128(z);
            if ((u128)r * r == z) {
                uint64_t g = gcd64(a + r, n);
                if (g > 1 && g < n) return g;
                g = gcd64(a > r ? a - r : r - a, n);
                if (g > 1 && g < n) return g;
            }
        }
    }
    return 0;
}

/* --- dispatcher: an escalating ladder mirroring the Python strategies.factor --- */
static uint64_t split(uint64_t n) {
    for (uint64_t p = 2; p < 65536 && p * p <= n; p++)
        if (n % p == 0) return p;
    uint64_t f;
    if ((f = fermat(n, 1L << 13)))      return f;   /* close factors */
    if ((f = rho(n, 1L << 16, NULL)))   return f;   /* small factor */
    if ((f = pm1(n, 100000)))           return f;   /* smooth p-1 */
    if ((f = squfof(n, 1L << 22, NULL)))return f;   /* balanced split */
    if ((f = pp1(n, 20000, 5)) || (f = pp1(n, 20000, 7))) return f;  /* smooth p+1 */
    if ((f = hart(n, 1L << 16)))        return f;   /* rational ratio */
    if ((f = lehman(n, 1L << 14)))      return f;
    if ((f = rho(n, 1L << 26, NULL)))   return f;   /* generic last resort */
    return 0;
}
static int full_factor(uint64_t n, uint64_t *out) {
    int cnt = 0;
    uint64_t stack[128]; int sp = 0;
    stack[sp++] = n;
    while (sp) {
        uint64_t m = stack[--sp];
        if (m == 1) continue;
        if (is_prime64(m)) { out[cnt++] = m; continue; }
        uint64_t d = split(m);
        if (d == 0 || d == m) { out[cnt++] = m; continue; } /* give up: record composite */
        stack[sp++] = d;
        stack[sp++] = m / d;
    }
    /* insertion sort (few factors) */
    for (int i = 1; i < cnt; i++) {
        uint64_t v = out[i]; int j = i - 1;
        while (j >= 0 && out[j] > v) { out[j + 1] = out[j]; j--; }
        out[j + 1] = v;
    }
    return cnt;
}

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* xorshift64 prng for the benchmark */
static uint64_t rng_state = 20261201ULL;
static uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x; return x;
}
static uint64_t rand_prime(int bits) {
    uint64_t lo = 1ULL << (bits - 1);
    for (;;) {
        uint64_t x = (lo + (xrand() % lo)) | 1ULL;
        if (is_prime64(x)) return x;
    }
}

static void run_bench(int samples) {
    printf("C kernel benchmark (Montgomery rho vs SQUFOF), %d random balanced semiprimes/size\n", samples);
    printf("%5s %14s %14s %12s %12s\n", "bits", "rho_us", "squfof_us", "rho_ok", "squfof_ok");
    int sizes[] = {32, 40, 48, 56, 62};
    for (int si = 0; si < 5; si++) {
        int bits = sizes[si], fb = bits / 2;
        double trho = 0, tsq = 0; int okr = 0, oks = 0;
        for (int s = 0; s < samples; s++) {
            uint64_t p = rand_prime(fb), q = rand_prime(fb);
            while (q == p) q = rand_prime(fb);
            uint64_t n = p * q;
            long it;
            double t0 = now_s(); uint64_t fr = rho(n, 1L << 26, &it); trho += now_s() - t0;
            if (fr && n % fr == 0) okr++;
            t0 = now_s(); uint64_t fs = squfof(n, 1L << 26, &it); tsq += now_s() - t0;
            if (fs && n % fs == 0) oks++;
        }
        printf("%5d %14.3f %14.3f %10d/%d %10d/%d\n", bits,
               trho / samples * 1e6, tsq / samples * 1e6, okr, samples, oks, samples);
    }
}

static void factor_print(uint64_t n) {
    uint64_t out[128];
    double t0 = now_s();
    int cnt = full_factor(n, out);
    double dt = now_s() - t0;
    uint64_t prod = 1; for (int i = 0; i < cnt; i++) prod *= out[i];
    printf("%llu =", (unsigned long long)n);
    for (int i = 0; i < cnt; i++) printf("%s %llu", i ? " *" : "", (unsigned long long)out[i]);
    printf("   [%.3f ms%s]\n", dt * 1e3, prod == n ? "" : " VERIFY-FAIL");
}

int main(int argc, char **argv) {
    init_masks();
    init_primes();
    if (argc >= 2 && strcmp(argv[1], "--bench") == 0) {
        int samples = 200;
        for (int i = 2; i < argc - 1; i++)
            if (strcmp(argv[i], "--samples") == 0) samples = atoi(argv[i + 1]);
        run_bench(samples);
        return 0;
    }
    if (argc >= 3 && strcmp(argv[1], "--challenges") == 0) {
        FILE *f = fopen(argv[2], "r");
        if (!f) { perror("open"); return 1; }
        char line[4096];
        int done = 0, skipped = 0;
        double total = 0;
        while (fgets(line, sizeof line, f)) {
            if (line[0] == '#' || line[0] == '\n') continue;
            /* The token may exceed 63 bits; detect overflow to skip bignum inputs. */
            size_t digits = strspn(line, "0123456789");
            if (digits == 0) continue;
            unsigned long long nn = strtoull(line, NULL, 10);
            if (digits > 18 && nn >= (1ULL << 63)) { skipped++; continue; }
            if (nn >= (1ULL << 63) || nn < 2) { skipped++; continue; }
            double t0 = now_s();
            uint64_t out[128]; int cnt = full_factor(nn, out);
            double dt = now_s() - t0; total += dt;
            uint64_t prod = 1; for (int i = 0; i < cnt; i++) prod *= out[i];
            printf("%20llu -> %d factors  [%.3f ms]%s\n", nn, cnt, dt * 1e3,
                   prod == nn ? "" : "  VERIFY-FAIL");
            done++;
        }
        fclose(f);
        printf("factored %d word-size challenges in %.3f ms; skipped %d (>=2^63, need bignum)\n",
               done, total * 1e3, skipped);
        return 0;
    }
    if (argc < 2) {
        fprintf(stderr, "usage: %s N... | --challenges FILE | --bench [--samples S]\n", argv[0]);
        return 2;
    }
    for (int i = 1; i < argc; i++) {
        size_t digits = strspn(argv[i], "0123456789");
        unsigned long long n = strtoull(argv[i], NULL, 10);
        if (argv[i][digits] != '\0' || (digits > 18 && n >= (1ULL << 63)) || n >= (1ULL << 63)) {
            printf("%s: out of word-size range (N >= 2^63); this build needs a bignum backend\n", argv[i]);
            continue;
        }
        factor_print(n);
    }
    return 0;
}
