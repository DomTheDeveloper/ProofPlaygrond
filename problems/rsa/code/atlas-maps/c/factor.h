/* Bounded, verified-or-abstain factoring engine. C/GMP port of factor_portfolio.py.
 *
 * Every engine returns a *verified* proper divisor (checked by exact division) or
 * abstains when its budget is spent. No routine claims to factor a balanced RSA
 * modulus; ECM time is governed by the smaller factor, not by log N.
 */
#ifndef FE_FACTOR_H
#define FE_FACTOR_H

#include <gmp.h>
#include <stddef.h>

typedef struct {
    unsigned long trial_bound;   /* strip primes up to here first            */
    unsigned long fermat_steps;  /* near-balanced split attempt              */
    unsigned long rho_iters;     /* Pollard rho polynomial steps per restart */
    int           rho_restarts;
    unsigned long pm1_b1, pm1_b2;/* Pollard p-1 stage bounds (b2<=b1: no st.2)*/
    unsigned long pp1_b1, pp1_b2;/* Williams p+1 stage bounds                */
    unsigned long ecm_b1, ecm_b2;/* Lenstra ECM stage bounds (b2<=b1: no st.2)*/
    int           ecm_curves;
    double        seconds;       /* wall-clock budget; <=0 means unlimited   */
    unsigned long seed;          /* 0 => derive a reproducible seed from N   */
} fe_options;

void fe_default_options(fe_options *o);  /* mirrors Python DEFAULT_OPTIONS    */
void fe_strong_options(fe_options *o);   /* mirrors Python STRONG_OPTIONS     */

typedef struct {
    char   **factors;    /* sorted decimal strings of the prime factors found */
    size_t   n_factors;
    char    *remaining;  /* decimal cofactor left unfactored ("1" if complete)*/
    int      complete;   /* 1 iff fully split and the product checks out       */
    char     method[64]; /* last engine that produced a split, or "none"       */
    double   seconds;
} fe_result;

void fe_result_clear(fe_result *r);

/* Primality: GMP Baillie-PSW + Miller-Rabin (no known counterexample). */
int  fe_is_prime(const mpz_t n);

/* Individual engines: set out to a verified proper divisor and return 1, else 0. */
int  fe_fermat(const mpz_t n, unsigned long max_steps, mpz_t out);
int  fe_pollard_rho(const mpz_t n, unsigned long max_iters, gmp_randstate_t rs, mpz_t out);
int  fe_pollard_pm1(const mpz_t n, unsigned long b1, unsigned long b2, mpz_t out);
int  fe_williams_pp1(const mpz_t n, unsigned long b1, unsigned long b2, mpz_t out);
int  fe_ecm(const mpz_t n, unsigned long b1, unsigned long b2, int curves,
            gmp_randstate_t rs, double deadline, mpz_t out);

/* Full factorization under the options' budgets. */
void fe_factor(const mpz_t n, const fe_options *opt, fe_result *out);

/* Weak indicator: fast red-flag screen a secure RSA modulus does not trip. */
typedef struct {
    int    appears_weak;
    char   findings[8][48];
    int    n_findings;
    double seconds;
} fe_weak;

void fe_weakness_scan(const mpz_t n, fe_weak *out);

#endif /* FE_FACTOR_H */
