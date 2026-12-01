/* Bounded, verified-or-abstain factoring engine. C/GMP. See factor.h. */
#define _POSIX_C_SOURCE 199309L   /* clock_gettime / CLOCK_MONOTONIC under -std=c11 */
#include "factor.h"

#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

/* ----------------------------------------------------------------------- */
/* Defaults (mirror factor_portfolio.DEFAULT_OPTIONS / STRONG_OPTIONS).     */
/* ----------------------------------------------------------------------- */

void fe_default_options(fe_options *o) {
    o->trial_bound = 1000000UL;
    o->fermat_steps = 16;
    o->rho_iters = 1UL << 20;
    o->rho_restarts = 8;
    o->pm1_b1 = 200000UL;  o->pm1_b2 = 5000000UL;
    o->pp1_b1 = 50000UL;   o->pp1_b2 = 1000000UL;
    o->ecm_b1 = 11000UL;   o->ecm_b2 = 1100000UL;
    o->ecm_curves = 40;
    o->seconds = 0.0;
    o->seed = 0;
}

void fe_strong_options(fe_options *o) {
    o->trial_bound = 2000000UL;
    o->fermat_steps = 200;
    o->rho_iters = 1UL << 22;
    o->rho_restarts = 8;
    o->pm1_b1 = 1000000UL;  o->pm1_b2 = 50000000UL;
    o->pp1_b1 = 200000UL;   o->pp1_b2 = 5000000UL;
    o->ecm_b1 = 250000UL;   o->ecm_b2 = 25000000UL;
    o->ecm_curves = 400;
    o->seconds = 0.0;
    o->seed = 0;
}

/* ----------------------------------------------------------------------- */
/* Timing and primality.                                                    */
/* ----------------------------------------------------------------------- */

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int fe_is_prime(const mpz_t n) { return mpz_probab_prime_p(n, 25) != 0; }

/* Accept d as a genuine proper divisor of n: set out=d, return 1; else 0. */
static int verify(const mpz_t n, const mpz_t d, mpz_t out) {
    if (mpz_cmp_ui(d, 1) <= 0 || mpz_cmp(d, n) >= 0) return 0;
    if (!mpz_divisible_p(n, d)) return 0;
    mpz_set(out, d);
    return 1;
}

/* ----------------------------------------------------------------------- */
/* Prime sieve: primes <= limit as an array (unsigned long).                */
/* ----------------------------------------------------------------------- */

static unsigned long *prime_sieve(unsigned long limit, size_t *out_n) {
    *out_n = 0;
    if (limit < 2) return NULL;
    unsigned char *flag = calloc(limit + 1, 1);
    if (!flag) return NULL;
    memset(flag + 2, 1, limit - 1);
    for (unsigned long p = 2; p * p <= limit; ++p)
        if (flag[p])
            for (unsigned long m = p * p; m <= limit; m += p) flag[m] = 0;
    size_t cnt = 0;
    for (unsigned long i = 2; i <= limit; ++i) cnt += flag[i];
    unsigned long *primes = malloc(cnt * sizeof(unsigned long));
    size_t j = 0;
    for (unsigned long i = 2; i <= limit; ++i) if (flag[i]) primes[j++] = i;
    free(flag);
    *out_n = cnt;
    return primes;
}

/* ----------------------------------------------------------------------- */
/* Fermat (near-balanced factors).                                          */
/* ----------------------------------------------------------------------- */

int fe_fermat(const mpz_t n, unsigned long max_steps, mpz_t out) {
    if (mpz_even_p(n)) { mpz_set_ui(out, 2); return verify(n, out, out); }
    int found = 0;
    mpz_t a, b2, b;
    mpz_inits(a, b2, b, NULL);
    mpz_sqrt(a, n);
    if (mpz_perfect_square_p(n)) { mpz_set(out, a); mpz_clears(a, b2, b, NULL); return mpz_cmp_ui(out,1)>0; }
    mpz_add_ui(a, a, 1);
    for (unsigned long i = 0; i < max_steps; ++i) {
        mpz_mul(b2, a, a); mpz_sub(b2, b2, n);     /* b2 = a^2 - n */
        if (mpz_perfect_square_p(b2)) {
            mpz_sqrt(b, b2);
            mpz_sub(b, a, b);                        /* a - b */
            if (verify(n, b, out)) { found = 1; break; }
        }
        mpz_add_ui(a, a, 1);
    }
    mpz_clears(a, b2, b, NULL);
    return found;
}

/* ----------------------------------------------------------------------- */
/* Pollard rho, Brent's variant with batched gcd.                           */
/* ----------------------------------------------------------------------- */

int fe_pollard_rho(const mpz_t n, unsigned long max_iters, gmp_randstate_t rs, mpz_t out) {
    if (mpz_even_p(n)) { mpz_set_ui(out, 2); return verify(n, out, out); }
    if (mpz_cmp_ui(n, 4) < 0 || fe_is_prime(n)) return 0;
    int found = 0;
    mpz_t y, c, x, ys, q, g, t, one;
    mpz_inits(y, c, x, ys, q, g, t, one, NULL);
    mpz_set_ui(one, 1);
    mpz_urandomm(c, rs, n); if (mpz_sgn(c) == 0) mpz_set_ui(c, 1);
    mpz_urandomm(y, rs, n);
    mpz_set_ui(q, 1);
    unsigned long m = 128, r = 1, iters = 0;
    mpz_set(g, one);
    mpz_set(x, y); mpz_set(ys, y);
    while (mpz_cmp_ui(g, 1) == 0 && iters < max_iters) {
        mpz_set(x, y);
        for (unsigned long i = 0; i < r; ++i) { mpz_mul(y, y, y); mpz_add(y, y, c); mpz_mod(y, y, n); }
        unsigned long k = 0;
        while (k < r && mpz_cmp_ui(g, 1) == 0 && iters < max_iters) {
            mpz_set(ys, y);
            unsigned long lim = (m < r - k) ? m : r - k;
            for (unsigned long i = 0; i < lim; ++i) {
                mpz_mul(y, y, y); mpz_add(y, y, c); mpz_mod(y, y, n);
                mpz_sub(t, x, y); mpz_mul(q, q, t); mpz_mod(q, q, n);
                ++iters;
            }
            mpz_gcd(g, q, n);
            k += m;
        }
        r <<= 1;
    }
    if (mpz_cmp(g, n) == 0) {                 /* batch swallowed the factor: back up */
        mpz_set_ui(g, 1);
        do {
            mpz_mul(ys, ys, ys); mpz_add(ys, ys, c); mpz_mod(ys, ys, n);
            mpz_sub(t, x, ys); mpz_abs(t, t); mpz_gcd(g, t, n);
        } while (mpz_cmp_ui(g, 1) == 0 && mpz_cmp(ys, x) != 0);
    }
    if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) found = verify(n, g, out);
    mpz_clears(y, c, x, ys, q, g, t, one, NULL);
    return found;
}

/* ----------------------------------------------------------------------- */
/* Pollard p-1, two stages.                                                 */
/* ----------------------------------------------------------------------- */

int fe_pollard_pm1(const mpz_t n, unsigned long b1, unsigned long b2, mpz_t out) {
    if (mpz_even_p(n)) { mpz_set_ui(out, 2); return verify(n, out, out); }
    if (mpz_cmp_ui(n, 4) < 0 || fe_is_prime(n)) return 0;
    int found = 0;
    size_t np;
    unsigned long *primes = prime_sieve(b2 > b1 ? b2 : b1, &np);
    if (!primes) return 0;
    mpz_t a, g, t;
    mpz_inits(a, g, t, NULL);
    mpz_set_ui(a, 2);
    /* Stage 1: a <- a ^ (prod p^e, p^e <= b1). */
    for (size_t i = 0; i < np && primes[i] <= b1; ++i) {
        unsigned long p = primes[i], pe = p;
        while (pe <= b1 / p) pe *= p;
        mpz_powm_ui(a, a, pe, n);
    }
    mpz_sub_ui(t, a, 1); mpz_gcd(g, t, n);
    if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) { found = verify(n, g, out); goto done; }
    if (mpz_cmp(g, n) == 0 || b2 <= b1) goto done;
    /* Stage 2: accumulate prod (a^q - 1) over primes q in (b1, b2], stepping by gaps. */
    {
        mpz_t acc, last, step, tmp;
        mpz_inits(acc, last, step, tmp, NULL);
        /* gap powers cache is tiny; recompute a^gap directly (gaps are small). */
        size_t i = 0;
        while (i < np && primes[i] <= b1) ++i;
        if (i < np) {
            mpz_powm_ui(last, a, primes[i], n);
            mpz_sub_ui(acc, last, 1); mpz_mod(acc, acc, n);
            unsigned long prev = primes[i];
            for (++i; i < np; ++i) {
                unsigned long gap = primes[i] - prev;
                mpz_powm_ui(step, a, gap, n);
                mpz_mul(last, last, step); mpz_mod(last, last, n);
                mpz_sub_ui(tmp, last, 1); mpz_mul(acc, acc, tmp); mpz_mod(acc, acc, n);
                prev = primes[i];
            }
            mpz_gcd(g, acc, n);
            if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) found = verify(n, g, out);
        }
        mpz_clears(acc, last, step, tmp, NULL);
    }
done:
    free(primes);
    mpz_clears(a, g, t, NULL);
    return found;
}

/* ----------------------------------------------------------------------- */
/* Williams p+1 via Lucas V_e (Q=1), two stages, seeds {5,8,23}.            */
/* ----------------------------------------------------------------------- */

/* V_e of the Lucas chain with V_1 = v, Q = 1, by binary doubling, mod n. */
static void lucas_v(mpz_t res, const mpz_t v, unsigned long e, const mpz_t n) {
    if (e == 0) { mpz_set_ui(res, 2); mpz_mod(res, res, n); return; }
    mpz_t v0, v1, t;
    mpz_inits(v0, v1, t, NULL);
    mpz_mod(v0, v, n);                       /* V_1 */
    mpz_mul(v1, v, v); mpz_sub_ui(v1, v1, 2); mpz_mod(v1, v1, n);  /* V_2 */
    int hb = -1;
    for (int b = 8 * (int)sizeof(unsigned long) - 1; b >= 0; --b)
        if ((e >> b) & 1UL) { hb = b; break; }
    for (int b = hb - 1; b >= 0; --b) {
        if ((e >> b) & 1UL) {               /* bit 1: v0 <- v0*v1 - v ; v1 <- v1^2 - 2 */
            mpz_mul(t, v0, v1); mpz_sub(t, t, v); mpz_mod(t, t, n);
            mpz_mul(v1, v1, v1); mpz_sub_ui(v1, v1, 2); mpz_mod(v1, v1, n);
            mpz_set(v0, t);
        } else {                            /* bit 0: v1 <- v0*v1 - v ; v0 <- v0^2 - 2 */
            mpz_mul(t, v0, v1); mpz_sub(t, t, v); mpz_mod(t, t, n);
            mpz_mul(v0, v0, v0); mpz_sub_ui(v0, v0, 2); mpz_mod(v0, v0, n);
            mpz_set(v1, t);
        }
    }
    mpz_set(res, v0);
    mpz_clears(v0, v1, t, NULL);
}

int fe_williams_pp1(const mpz_t n, unsigned long b1, unsigned long b2, mpz_t out) {
    if (mpz_even_p(n)) { mpz_set_ui(out, 2); return verify(n, out, out); }
    if (mpz_cmp_ui(n, 4) < 0 || fe_is_prime(n)) return 0;
    static const unsigned long seeds[] = {5, 8, 23};
    int found = 0;
    size_t np;
    unsigned long *primes = prime_sieve(b2 > b1 ? b2 : b1, &np);
    if (!primes) return 0;
    mpz_t v, g, t, acc, vq;
    mpz_inits(v, g, t, acc, vq, NULL);
    for (int s = 0; s < 3 && !found; ++s) {
        mpz_set_ui(v, seeds[s]); mpz_mod(v, v, n);
        for (size_t i = 0; i < np && primes[i] <= b1; ++i) {       /* stage 1 */
            unsigned long p = primes[i], pe = p;
            while (pe <= b1 / p) pe *= p;
            unsigned long k = pe;
            while (k > 1) { lucas_v(v, v, p, n); k /= p; }
        }
        mpz_sub_ui(t, v, 2); mpz_gcd(g, t, n);
        if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) { found = verify(n, g, out); break; }
        if (mpz_cmp(g, n) == 0 || b2 <= b1) continue;
        mpz_set_ui(acc, 1);                                        /* stage 2 */
        for (size_t i = 0; i < np; ++i) {
            if (primes[i] <= b1) continue;
            lucas_v(vq, v, primes[i], n);
            mpz_sub_ui(t, vq, 2); mpz_mul(acc, acc, t); mpz_mod(acc, acc, n);
        }
        mpz_gcd(g, acc, n);
        if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) { found = verify(n, g, out); break; }
    }
    free(primes);
    mpz_clears(v, g, t, acc, vq, NULL);
    return found;
}

/* ----------------------------------------------------------------------- */
/* Lenstra ECM, Montgomery curves (XZ), Suyama parametrization, two stages. */
/* ----------------------------------------------------------------------- */

typedef struct { mpz_t a24, n, t1, t2, t3, t4; } mont_ctx;

static void mont_init(mont_ctx *c, const mpz_t n) {
    mpz_inits(c->a24, c->t1, c->t2, c->t3, c->t4, NULL);
    mpz_init_set(c->n, n);
}
static void mont_clear(mont_ctx *c) {
    mpz_clears(c->a24, c->n, c->t1, c->t2, c->t3, c->t4, NULL);
}

/* (X2:Z2) = 2*(X:Z). */
static void mont_double(mpz_t X2, mpz_t Z2, const mpz_t X, const mpz_t Z, mont_ctx *c) {
    mpz_add(c->t1, X, Z); mpz_mul(c->t1, c->t1, c->t1); mpz_mod(c->t1, c->t1, c->n); /* (X+Z)^2 */
    mpz_sub(c->t2, X, Z); mpz_mul(c->t2, c->t2, c->t2); mpz_mod(c->t2, c->t2, c->n); /* (X-Z)^2 */
    mpz_sub(c->t3, c->t1, c->t2);                                                    /* 4XZ      */
    mpz_mul(X2, c->t1, c->t2); mpz_mod(X2, X2, c->n);
    mpz_mul(c->t4, c->a24, c->t3); mpz_add(c->t4, c->t4, c->t2); mpz_mul(Z2, c->t3, c->t4); mpz_mod(Z2, Z2, c->n);
}

/* (Xs:Zs) = (Xp:Zp) + (Xq:Zq) given difference (Xd:Zd). */
static void mont_add(mpz_t Xs, mpz_t Zs, const mpz_t Xp, const mpz_t Zp,
                     const mpz_t Xq, const mpz_t Zq, const mpz_t Xd, const mpz_t Zd, mont_ctx *c) {
    mpz_sub(c->t1, Xp, Zp); mpz_add(c->t2, Xq, Zq); mpz_mul(c->t1, c->t1, c->t2); mpz_mod(c->t1, c->t1, c->n);
    mpz_add(c->t2, Xp, Zp); mpz_sub(c->t3, Xq, Zq); mpz_mul(c->t2, c->t2, c->t3); mpz_mod(c->t2, c->t2, c->n);
    mpz_add(c->t3, c->t1, c->t2); mpz_mul(c->t3, c->t3, c->t3); mpz_mod(c->t3, c->t3, c->n);
    mpz_sub(c->t4, c->t1, c->t2); mpz_mul(c->t4, c->t4, c->t4); mpz_mod(c->t4, c->t4, c->n);
    mpz_mul(Xs, Zd, c->t3); mpz_mod(Xs, Xs, c->n);
    mpz_mul(Zs, Xd, c->t4); mpz_mod(Zs, Zs, c->n);
}

/* (Rx:Rz) = k*(Px:Pz) by the Montgomery ladder (k >= 1). */
static void mont_ladder(mpz_t Rx, mpz_t Rz, unsigned long k,
                        const mpz_t Px, const mpz_t Pz, mont_ctx *c) {
    if (k == 0) { mpz_set_ui(Rx, 0); mpz_set_ui(Rz, 0); return; }
    if (k == 1) { mpz_set(Rx, Px); mpz_set(Rz, Pz); return; }
    mpz_t x0,z0,x1,z1,tx,tz;
    mpz_inits(x0,z0,x1,z1,tx,tz,NULL);
    mpz_set(x0,Px); mpz_set(z0,Pz);
    mont_double(x1,z1,Px,Pz,c);
    int hb=-1;
    for (int b=8*(int)sizeof(unsigned long)-1;b>=0;--b) if((k>>b)&1UL){hb=b;break;}
    for (int b=hb-1;b>=0;--b){
        if((k>>b)&1UL){
            mont_add(tx,tz,x0,z0,x1,z1,Px,Pz,c); mpz_set(x0,tx); mpz_set(z0,tz);
            mont_double(x1,z1,x1,z1,c);
        } else {
            mont_add(tx,tz,x0,z0,x1,z1,Px,Pz,c); mpz_set(x1,tx); mpz_set(z1,tz);
            mont_double(x0,z0,x0,z0,c);
        }
    }
    mpz_set(Rx,x0); mpz_set(Rz,z0);
    mpz_clears(x0,z0,x1,z1,tx,tz,NULL);
}

/* One Suyama curve. Returns 1 with a verified divisor in out, else 0. */
static int ecm_one_curve(const mpz_t n, unsigned long b1, unsigned long b2,
                         const mpz_t sigma, const unsigned long *primes, size_t np, mpz_t out) {
    int found = 0;
    mont_ctx c; mont_init(&c, n);
    mpz_t u,v,X,Z,num,den,g,Rx,Rz;
    mpz_inits(u,v,X,Z,num,den,g,Rx,Rz,NULL);
    /* u = sigma^2 - 5 ; v = 4 sigma. */
    mpz_mul(u, sigma, sigma); mpz_sub_ui(u, u, 5); mpz_mod(u, u, n);
    mpz_mul_ui(v, sigma, 4); mpz_mod(v, v, n);
    mpz_powm_ui(X, u, 3, n);                 /* X0 = u^3 */
    mpz_powm_ui(Z, v, 3, n);                 /* Z0 = v^3 */
    /* num = (v-u)^3 (3u+v) ; den = 4 u^3 v ; a24 = num/den. */
    mpz_sub(num, v, u); mpz_powm_ui(num, num, 3, n);
    mpz_mul_ui(g, u, 3); mpz_add(g, g, v); mpz_mul(num, num, g); mpz_mod(num, num, n);
    mpz_powm_ui(den, u, 3, n); mpz_mul(den, den, v); mpz_mul_ui(den, den, 4); mpz_mod(den, den, n);
    mpz_gcd(g, den, n);
    if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) { found = verify(n, g, out); goto done; }
    if (!mpz_invert(c.a24, den, n)) goto done;      /* gcd(den,n) was 1 or n */
    mpz_mul(c.a24, c.a24, num); mpz_mod(c.a24, c.a24, n);
    /* Stage 1: multiply point by each prime power <= b1. */
    for (size_t i = 0; i < np && primes[i] <= b1; ++i) {
        unsigned long p = primes[i], pe = p;
        while (pe <= b1 / p) pe *= p;
        mont_ladder(Rx, Rz, pe, X, Z, &c);
        mpz_set(X, Rx); mpz_set(Z, Rz);
    }
    mpz_gcd(g, Z, n);
    if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) { found = verify(n, g, out); goto done; }
    if (mpz_cmp(g, n) == 0 || b2 <= b1) goto done;
    /* Stage 2 (baby-step/giant-step on x-coordinates). */
    {
        unsigned long D = 2; { unsigned long r = 0; while ((r+1)*(r+1) <= b2) ++r; if (r > D) D = r; }
        unsigned long half = D/2 + 1;
        mpz_t *bx = malloc((half+1)*sizeof(mpz_t)), *bz = malloc((half+1)*sizeof(mpz_t));
        for (unsigned long j = 0; j <= half; ++j) { mpz_init(bx[j]); mpz_init(bz[j]); }
        mpz_set(bx[1], X); mpz_set(bz[1], Z);                 /* 1*P */
        mpz_t px,pz,cx,cz,DX,DZ,gx,gz,acc,cross;
        mpz_inits(px,pz,cx,cz,DX,DZ,gx,gz,acc,cross,NULL);
        if (half >= 2) { mont_double(bx[2], bz[2], X, Z, &c); }
        mpz_set(px,X); mpz_set(pz,Z);                         /* (j-2)*P start = 1*P for j=3 */
        if (half >= 2) { mpz_set(cx,bx[2]); mpz_set(cz,bz[2]); }
        for (unsigned long j = 3; j <= half; ++j) {
            mont_add(bx[j], bz[j], cx, cz, X, Z, px, pz, &c); /* jP = (j-1)P + P, diff (j-2)P */
            mpz_set(px,cx); mpz_set(pz,cz); mpz_set(cx,bx[j]); mpz_set(cz,bz[j]);
        }
        mont_ladder(DX, DZ, D, X, Z, &c);
        unsigned long last_m = (unsigned long)-1;
        mpz_set_ui(acc, 1);
        for (size_t i = 0; i < np; ++i) {
            unsigned long q = primes[i];
            if (q <= b1 || q > b2) continue;
            unsigned long m = (q + D/2) / D;
            long e = (long)q - (long)(m*D);
            if (m != last_m) { mont_ladder(gx, gz, m, DX, DZ, &c); last_m = m; }
            if (e == 0) { mpz_mul(acc, acc, gz); mpz_mod(acc, acc, n); }
            else {
                unsigned long ae = (e < 0) ? (unsigned long)(-e) : (unsigned long)e;
                /* cross = Xg*Zj - Xj*Zg */
                mpz_mul(cross, gx, bz[ae]); mpz_submul(cross, bx[ae], gz); mpz_mod(cross, cross, n);
                mpz_mul(acc, acc, cross); mpz_mod(acc, acc, n);
            }
            if (mpz_sgn(acc) == 0) break;
        }
        mpz_gcd(g, acc, n);
        if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, n) < 0) found = verify(n, g, out);
        for (unsigned long j = 0; j <= half; ++j) { mpz_clear(bx[j]); mpz_clear(bz[j]); }
        free(bx); free(bz);
        mpz_clears(px,pz,cx,cz,DX,DZ,gx,gz,acc,cross,NULL);
    }
done:
    mpz_clears(u,v,X,Z,num,den,g,Rx,Rz,NULL);
    mont_clear(&c);
    return found;
}

int fe_ecm(const mpz_t n, unsigned long b1, unsigned long b2, int curves,
           gmp_randstate_t rs, double deadline, mpz_t out) {
    if (mpz_even_p(n)) { mpz_set_ui(out, 2); return verify(n, out, out); }
    if (mpz_cmp_ui(n, 4) < 0 || fe_is_prime(n)) return 0;
    if (b2 < b1) b2 = b1;
    size_t np;
    unsigned long *primes = prime_sieve(b2, &np);
    if (!primes) return 0;
    int found = 0;
    mpz_t nm6;
    mpz_init(nm6);
    mpz_sub_ui(nm6, n, 6);
    /* Curves are independent, so run them across cores (OpenMP). Each thread owns
       its RNG and scratch; the first to split copies the factor to `out` under a
       critical section and sets the shared early-exit flag. Serial if no OpenMP. */
    unsigned long base_seed;
    { mpz_t s; mpz_init(s); mpz_urandomb(s, rs, 32); base_seed = mpz_get_ui(s); mpz_clear(s); }
#ifdef _OPENMP
    #pragma omp parallel
#endif
    {
        gmp_randstate_t trs;
        gmp_randinit_default(trs);
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        gmp_randseed_ui(trs, base_seed + 0x9e3779b9UL * (unsigned long)(tid + 1));
        mpz_t sigma, lout;
        mpz_inits(sigma, lout, NULL);
#ifdef _OPENMP
        #pragma omp for schedule(dynamic, 1)
#endif
        for (int k = 0; k < curves; ++k) {
            if (found) continue;                       /* benign racy read: early exit */
            if (deadline > 0 && now_sec() > deadline) continue;
            mpz_urandomm(sigma, trs, nm6); mpz_add_ui(sigma, sigma, 6);  /* [6, n-1) */
            if (ecm_one_curve(n, b1, b2, sigma, primes, np, lout)) {
#ifdef _OPENMP
                #pragma omp critical
#endif
                { if (!found) { mpz_set(out, lout); found = 1; } }
            }
        }
        mpz_clears(sigma, lout, NULL);
        gmp_randclear(trs);
    }
    mpz_clear(nm6);
    free(primes);
    return found;
}

/* ----------------------------------------------------------------------- */
/* Perfect power: out = primitive base, *exp set, when n = base^exp.        */
/* ----------------------------------------------------------------------- */

static int perfect_power(const mpz_t n, mpz_t base, unsigned long *exp) {
    if (mpz_cmp_ui(n, 4) < 0) return 0;
    unsigned long bits = mpz_sizeinbase(n, 2);
    mpz_t r, p;
    mpz_inits(r, p, NULL);
    int ok = 0;
    for (unsigned long k = bits; k >= 2; --k) {
        if (mpz_root(r, n, k)) {           /* exact k-th root */
            mpz_set(base, r); *exp = k; ok = 1; break;
        }
    }
    mpz_clears(r, p, NULL);
    return ok;
}

/* ----------------------------------------------------------------------- */
/* Dynamic factor list + dispatcher.                                        */
/* ----------------------------------------------------------------------- */

typedef struct { mpz_t *v; size_t n, cap; } mpz_vec;
static void vec_init(mpz_vec *s) { s->v = NULL; s->n = 0; s->cap = 0; }
static void vec_push(mpz_vec *s, const mpz_t x) {
    if (s->n == s->cap) { s->cap = s->cap ? 2*s->cap : 8; s->v = realloc(s->v, s->cap*sizeof(mpz_t)); }
    mpz_init_set(s->v[s->n++], x);
}
static void vec_clear(mpz_vec *s) { for (size_t i=0;i<s->n;++i) mpz_clear(s->v[i]); free(s->v); }
static int mpz_cmp_qsort(const void *a, const void *b) { return mpz_cmp(*(const mpz_t*)a, *(const mpz_t*)b); }

/* Find one verified divisor of composite m; return 1 and set d, else 0. */
static int split_once(const mpz_t m, const fe_options *o, gmp_randstate_t rs,
                      double deadline, char *method, mpz_t d) {
    if (fe_fermat(m, o->fermat_steps ? o->fermat_steps : 16, d)) { strcpy(method,"fermat"); return 1; }
    for (int i = 0; i < (o->rho_restarts ? o->rho_restarts : 1); ++i) {
        if (deadline > 0 && now_sec() > deadline) break;
        if (fe_pollard_rho(m, o->rho_iters, rs, d)) { strcpy(method,"pollard_rho"); return 1; }
    }
    if ((deadline <= 0 || now_sec() <= deadline) && o->pm1_b1 >= 2 &&
        fe_pollard_pm1(m, o->pm1_b1, o->pm1_b2, d)) { strcpy(method,"pollard_pminus1"); return 1; }
    if ((deadline <= 0 || now_sec() <= deadline) && o->pp1_b1 >= 2 &&
        fe_williams_pp1(m, o->pp1_b1, o->pp1_b2, d)) { strcpy(method,"williams_pplus1"); return 1; }
    if (o->ecm_curves > 0 && o->ecm_b1 >= 2 &&
        fe_ecm(m, o->ecm_b1, o->ecm_b2, o->ecm_curves, rs, deadline, d)) { strcpy(method,"lenstra_ecm"); return 1; }
    return 0;
}

void fe_factor(const mpz_t n, const fe_options *opt, fe_result *out) {
    fe_options o = *opt;
    double t0 = now_sec();
    double deadline = (o.seconds > 0) ? t0 + o.seconds : 0;
    memset(out, 0, sizeof(*out));
    strcpy(out->method, "none");

    gmp_randstate_t rs; gmp_randinit_default(rs);
    unsigned long seed = o.seed;
    if (seed == 0) seed = (unsigned long)mpz_get_ui(n) ^ 0x5A17UL;
    gmp_randseed_ui(rs, seed);

    mpz_vec factors; vec_init(&factors);
    mpz_t rem, cof, d, cofac;
    mpz_inits(rem, cof, d, cofac, NULL);
    mpz_set_ui(rem, 1);

    mpz_t work; mpz_init_set(work, n);

    /* Trial division up to the bound. */
    size_t np;
    unsigned long *primes = prime_sieve(o.trial_bound, &np);
    for (size_t i = 0; i < np; ++i) {
        unsigned long p = primes[i];
        if (mpz_cmp_ui(work, (unsigned long)p*p) < 0) break;
        while (mpz_divisible_ui_p(work, p)) {
            mpz_t pp; mpz_init_set_ui(pp, p); vec_push(&factors, pp); mpz_clear(pp);
            mpz_divexact_ui(work, work, p);
        }
    }
    free(primes);
    if (strcmp(out->method,"none")==0 && factors.n) strcpy(out->method,"trial_division");

    /* Stack of composite cofactors to split. */
    mpz_vec stack; vec_init(&stack);
    if (mpz_cmp_ui(work, 1) > 0) {
        if (fe_is_prime(work)) vec_push(&factors, work);
        else vec_push(&stack, work);
    }
    while (stack.n) {
        mpz_set(cof, stack.v[stack.n-1]); mpz_clear(stack.v[stack.n-1]); stack.n--;
        if (deadline > 0 && now_sec() > deadline) { mpz_mul(rem, rem, cof); continue; }
        /* perfect power: n = base^e, factor base once, repeat its factors e times. */
        mpz_t base; unsigned long e;
        mpz_init(base);
        if (perfect_power(cof, base, &e)) {
            fe_options so = o; so.seconds = deadline > 0 ? (deadline - now_sec()) : 0;
            fe_result sub; fe_factor(base, &so, &sub);
            if (sub.complete) {
                for (size_t i = 0; i < sub.n_factors; ++i)
                    for (unsigned long r = 0; r < e; ++r) {
                        mpz_t f; mpz_init_set_str(f, sub.factors[i], 10); vec_push(&factors, f); mpz_clear(f);
                    }
                strcpy(out->method, "perfect_power");
                fe_result_clear(&sub); mpz_clear(base); continue;
            }
            fe_result_clear(&sub);
        }
        mpz_clear(base);
        char method[64];
        if (!split_once(cof, &o, rs, deadline, method, d)) { mpz_mul(rem, rem, cof); continue; }
        strcpy(out->method, method);
        mpz_divexact(cofac, cof, d);
        for (int side = 0; side < 2; ++side) {
            const mpz_t *part = side ? (const mpz_t*)&cofac : (const mpz_t*)&d;
            if (fe_is_prime(*part)) vec_push(&factors, *part);
            else vec_push(&stack, *part);
        }
    }
    vec_clear(&stack);

    /* Sort factors; assemble result. */
    qsort(factors.v, factors.n, sizeof(mpz_t), mpz_cmp_qsort);
    out->n_factors = factors.n;
    out->factors = malloc(factors.n * sizeof(char*));
    for (size_t i = 0; i < factors.n; ++i) out->factors[i] = mpz_get_str(NULL, 10, factors.v[i]);
    out->remaining = mpz_get_str(NULL, 10, rem);
    out->complete = (mpz_cmp_ui(rem, 1) == 0) && factors.n > 0;

    /* Integrity: product of factors * remaining == n. */
    mpz_t prod; mpz_init_set(prod, rem);
    for (size_t i = 0; i < factors.n; ++i) mpz_mul(prod, prod, factors.v[i]);
    if (mpz_cmp(prod, n) != 0) { strcpy(out->method, "INTERNAL_ERROR"); out->complete = 0; }
    mpz_clear(prod);

    out->seconds = now_sec() - t0;
    vec_clear(&factors);
    mpz_clears(rem, cof, d, cofac, work, NULL);
    gmp_randclear(rs);
}

void fe_result_clear(fe_result *r) {
    if (r->factors) { for (size_t i=0;i<r->n_factors;++i) free(r->factors[i]); free(r->factors); }
    free(r->remaining);
    memset(r, 0, sizeof(*r));
}

/* ----------------------------------------------------------------------- */
/* Weak indicator.                                                          */
/* ----------------------------------------------------------------------- */

void fe_weakness_scan(const mpz_t n, fe_weak *out) {
    double t0 = now_sec();
    memset(out, 0, sizeof(*out));
    gmp_randstate_t rs; gmp_randinit_default(rs);
    gmp_randseed_ui(rs, (unsigned long)mpz_get_ui(n) ^ 0x5A17UL);
    mpz_t d, base; mpz_inits(d, base, NULL); unsigned long e;

    if (mpz_even_p(n)) strcpy(out->findings[out->n_findings++], "even_modulus");
    if (fe_is_prime(n)) { strcpy(out->findings[out->n_findings++], "not_a_semiprime");
        goto finish; }
    if (perfect_power(n, base, &e)) strcpy(out->findings[out->n_findings++], "perfect_power");
    /* small factor */
    {
        size_t np; unsigned long *primes = prime_sieve(1000000UL, &np);
        for (size_t i = 0; i < np; ++i) {
            if (mpz_cmp_ui(n, (unsigned long)primes[i]*primes[i]) < 0) break;
            if (mpz_divisible_ui_p(n, primes[i])) { strcpy(out->findings[out->n_findings++], "small_prime_factor"); break; }
        }
        free(primes);
    }
    if (fe_fermat(n, 200000UL, d)) strcpy(out->findings[out->n_findings++], "close_prime_factors");
    if (out->n_findings == 0) {
        for (int i = 0; i < 2; ++i) if (fe_pollard_rho(n, 1UL<<18, rs, d)) { strcpy(out->findings[out->n_findings++], "medium_factor_rho"); break; }
        if (fe_pollard_pm1(n, 50000UL, 1000000UL, d)) strcpy(out->findings[out->n_findings++], "smooth_p_minus_1");
        if (fe_williams_pp1(n, 20000UL, 400000UL, d)) strcpy(out->findings[out->n_findings++], "smooth_p_plus_1");
        if (out->n_findings == 0 && fe_ecm(n, 2000UL, 100000UL, 24, rs, 0, d)) strcpy(out->findings[out->n_findings++], "ecm_smooth_curve_order");
    }
finish:
    out->appears_weak = out->n_findings > 0;
    out->seconds = now_sec() - t0;
    mpz_clears(d, base, NULL);
    gmp_randclear(rs);
}
