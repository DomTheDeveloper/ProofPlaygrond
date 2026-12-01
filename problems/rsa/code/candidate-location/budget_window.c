/*
 * Exact reverse-budget planner for F(x) = a*N/x + b*x.
 *
 * For divisors x == r (mod m), put
 *   g = gcd(b*r*r - a*N, m), D = m*g,
 *   tau = b*r + a*N/r (mod D).
 * Then F(x) is an integer congruent to tau modulo D.  Let s0 be the
 * first such integer at least 2*sqrt(a*b*N).  For K >= 0, every divisor
 * in b*x*x - (s0+K*D)*x + a*N < 0 is represented by one of the K
 * scalar values s0, s0+D, ..., s0+(K-1)*D.
 *
 * This executable only plans the window.  It does not test these scalar
 * candidates, assert that factors have been found, or measure runtime.
 * Root verification and complete global coverage are separate operations.
 *
 * The weighted-sum geometry is classical.  Relevant primary sources:
 *   https://arxiv.org/html/1408.2608v3 (Hiary, local quadratic windows)
 *   https://arxiv.org/html/2105.11105v1 (Harvey--Hittmeir, Prop. 3.3)
 * The reverse-budget interval and partial-lift certificate are derived
 * directly from the identities above; no general exponent improvement
 * is claimed.
 *
 * Build: cc -std=c11 -O2 -Wall -Wextra -Wpedantic budget_window.c -lgmp
 * Usage: budget_window N a b m r K
 *        budget_window --check
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

#define INPUT_DIGIT_LIMIT ((size_t)65536)
#define SCHEMA "rsa-budget-window-v1"

typedef struct {
    mpz_t N, a, b, m, r, K;
    mpz_t g, D, tau, minimum_radicand, minimum_ceiling;
    mpz_t s0, T, delta, delta_root, lo, hi;
    mpz_t ap_first, ap_last, ap_count, scalar_last;
    int interval_empty;
    int ap_empty;
    int delta_square;
} BudgetWindow;

static void window_init(BudgetWindow *w)
{
    mpz_inits(w->N, w->a, w->b, w->m, w->r, w->K,
              w->g, w->D, w->tau, w->minimum_radicand,
              w->minimum_ceiling, w->s0, w->T, w->delta,
              w->delta_root, w->lo, w->hi, w->ap_first,
              w->ap_last, w->ap_count, w->scalar_last, NULL);
    w->interval_empty = 1;
    w->ap_empty = 1;
    w->delta_square = 0;
}

static void window_clear(BudgetWindow *w)
{
    mpz_clears(w->N, w->a, w->b, w->m, w->r, w->K,
               w->g, w->D, w->tau, w->minimum_radicand,
               w->minimum_ceiling, w->s0, w->T, w->delta,
               w->delta_root, w->lo, w->hi, w->ap_first,
               w->ap_last, w->ap_count, w->scalar_last, NULL);
}

/* Strict decimal parsing; no machine-integer conversion or budget loop. */
static int parse_decimal(mpz_t out, const char *text)
{
    size_t i = 0, digits = 0;
    if (text[0] == '+' || text[0] == '-')
        i = 1;
    if (text[i] == '\0')
        return 0;
    for (; text[i] != '\0'; ++i) {
        if (text[i] < '0' || text[i] > '9')
            return 0;
        ++digits;
        if (digits > INPUT_DIGIT_LIMIT)
            return 0;
    }
    /* GMP accepts a minus sign; remove an optional plus sign ourselves. */
    return mpz_set_str(out, text[0] == '+' ? text + 1 : text, 10) == 0;
}

static const char *validate_inputs(const BudgetWindow *w)
{
    mpz_t g;
    const char *error = NULL;
    if (mpz_cmp_ui(w->N, 2) < 0)
        return "N_must_be_at_least_2";
    if (mpz_sgn(w->a) <= 0 || mpz_sgn(w->b) <= 0)
        return "weights_must_be_positive";
    if (mpz_sgn(w->m) <= 0)
        return "modulus_must_be_positive";
    if (mpz_sgn(w->K) < 0)
        return "budget_must_be_nonnegative";
    mpz_init(g);
    mpz_gcd(g, w->N, w->m);
    if (mpz_cmp_ui(g, 1) != 0)
        error = "N_and_modulus_must_be_coprime";
    else {
        mpz_gcd(g, w->r, w->m);
        if (mpz_cmp_ui(g, 1) != 0)
            error = "residue_must_be_a_unit_modulo_m";
    }
    mpz_clear(g);
    return error;
}

/* Requires validated inputs.  Returns NULL on success. */
static const char *plan_window(BudgetWindow *w)
{
    mpz_t an, t0, t1, inverse, remainder, denominator;
    int nonsquare;
    const char *error = NULL;
    mpz_inits(an, t0, t1, inverse, remainder, denominator, NULL);

    w->interval_empty = 1;
    w->ap_empty = 1;
    w->delta_square = 0;
    mpz_set_ui(w->ap_count, 0);
    mpz_set_ui(w->scalar_last, 0);
    mpz_set_ui(w->lo, 0);
    mpz_set_ui(w->hi, 0);
    mpz_set_ui(w->ap_first, 0);
    mpz_set_ui(w->ap_last, 0);
    mpz_set_ui(w->delta_root, 0);

    /* Normalize signed residues, including the m=1, r=0 case. */
    mpz_mod(w->r, w->r, w->m);
    mpz_mul(an, w->a, w->N);
    mpz_mul(t0, w->r, w->r);
    mpz_mul(t0, t0, w->b);
    mpz_sub(t0, t0, an);
    mpz_gcd(w->g, t0, w->m);
    mpz_mul(w->D, w->m, w->g);

    if (mpz_cmp_ui(w->D, 1) == 0) {
        mpz_set_ui(w->tau, 0);
    } else {
        if (mpz_invert(inverse, w->r, w->D) == 0) {
            error = "internal_noninvertible_residue";
            goto done;
        }
        mpz_mul(t0, an, inverse);
        mpz_addmul(t0, w->b, w->r);
        mpz_mod(w->tau, t0, w->D);
    }

    mpz_mul(w->minimum_radicand, an, w->b);
    mpz_mul_2exp(w->minimum_radicand, w->minimum_radicand, 2);
    mpz_sqrtrem(w->minimum_ceiling, remainder, w->minimum_radicand);
    if (mpz_sgn(remainder) != 0)
        mpz_add_ui(w->minimum_ceiling, w->minimum_ceiling, 1);

    mpz_sub(t0, w->minimum_ceiling, w->tau);
    mpz_cdiv_q(t0, t0, w->D);
    mpz_mul(w->s0, t0, w->D);
    mpz_add(w->s0, w->s0, w->tau);
    mpz_mul(w->T, w->K, w->D);
    mpz_add(w->T, w->T, w->s0);
    if (mpz_sgn(w->K) > 0)
        mpz_sub(w->scalar_last, w->T, w->D);

    mpz_mul(w->delta, w->T, w->T);
    mpz_sub(w->delta, w->delta, w->minimum_radicand);
    if (mpz_sgn(w->delta) <= 0) {
        w->delta_square = mpz_sgn(w->delta) == 0;
        goto done;
    }

    mpz_sqrtrem(w->delta_root, remainder, w->delta);
    nonsquare = mpz_sgn(remainder) != 0;
    w->delta_square = !nonsquare;
    mpz_mul_2exp(denominator, w->b, 1);

    /* L = floor((T-h-e)/(2b))+1, U = floor((T+h-1+e)/(2b)). */
    mpz_sub(t0, w->T, w->delta_root);
    if (nonsquare)
        mpz_sub_ui(t0, t0, 1);
    mpz_fdiv_q(w->lo, t0, denominator);
    mpz_add_ui(w->lo, w->lo, 1);
    mpz_add(t0, w->T, w->delta_root);
    if (!nonsquare)
        mpz_sub_ui(t0, t0, 1);
    mpz_fdiv_q(w->hi, t0, denominator);
    if (mpz_cmp_ui(w->lo, 1) < 0)
        mpz_set_ui(w->lo, 1);
    if (mpz_cmp(w->lo, w->hi) > 0)
        goto done;
    w->interval_empty = 0;

    mpz_sub(t0, w->r, w->lo);
    mpz_mod(t0, t0, w->m);
    mpz_add(w->ap_first, w->lo, t0);
    mpz_sub(t0, w->hi, w->r);
    mpz_mod(t0, t0, w->m);
    mpz_sub(w->ap_last, w->hi, t0);
    if (mpz_cmp(w->ap_first, w->ap_last) > 0)
        goto done;
    w->ap_empty = 0;
    mpz_sub(t1, w->ap_last, w->ap_first);
    mpz_fdiv_q(w->ap_count, t1, w->m);
    mpz_add_ui(w->ap_count, w->ap_count, 1);

done:
    mpz_clears(an, t0, t1, inverse, remainder, denominator, NULL);
    return error;
}

static void json_integer(const char *key, const mpz_t value, int comma)
{
    printf("  \"%s\":\"", key);
    mpz_out_str(stdout, 10, value);
    printf("\"%s\n", comma ? "," : "");
}

static void json_nullable_integer(const char *key, const mpz_t value,
                                  int is_null, int comma)
{
    if (is_null)
        printf("  \"%s\":null%s\n", key, comma ? "," : "");
    else
        json_integer(key, value, comma);
}

static void print_window(const BudgetWindow *w)
{
    printf("{\n  \"schema\":\"%s\",\n", SCHEMA);
    printf("  \"status\":\"planned\",\n");
    printf("  \"domain\":\"positive_integer_x\",\n");
    printf("  \"form\":\"a*N/x+b*x\",\n");
    json_integer("N", w->N, 1);
    json_integer("a", w->a, 1);
    json_integer("b", w->b, 1);
    json_integer("m", w->m, 1);
    json_integer("r", w->r, 1);
    json_integer("K", w->K, 1);
    json_integer("g", w->g, 1);
    json_integer("D", w->D, 1);
    json_integer("tau", w->tau, 1);
    json_integer("minimum_radicand", w->minimum_radicand, 1);
    json_integer("minimum_ceiling", w->minimum_ceiling, 1);
    json_integer("s0", w->s0, 1);
    json_integer("T", w->T, 1);
    json_integer("threshold_discriminant", w->delta, 1);
    printf("  \"threshold_discriminant_square\":%s,\n",
           w->delta_square ? "true" : "false");
    printf("  \"interval_empty\":%s,\n",
           w->interval_empty ? "true" : "false");
    json_nullable_integer("lo", w->lo, w->interval_empty, 1);
    json_nullable_integer("hi", w->hi, w->interval_empty, 1);
    printf("  \"eligible_ap_empty\":%s,\n",
           w->ap_empty ? "true" : "false");
    json_nullable_integer("eligible_first", w->ap_first, w->ap_empty, 1);
    json_nullable_integer("eligible_last", w->ap_last, w->ap_empty, 1);
    json_integer("eligible_count", w->ap_count, 1);
    json_integer("candidate_step", w->D, 1);
    json_integer("candidate_count", w->K, 1);
    json_nullable_integer("candidate_first", w->s0, mpz_sgn(w->K) == 0, 1);
    json_nullable_integer("candidate_last", w->scalar_last,
                          mpz_sgn(w->K) == 0, 0);
    printf("}\n");
}

static int equal_decimal(const mpz_t value, const char *expected)
{
    mpz_t z;
    int equal;
    mpz_init(z);
    equal = mpz_set_str(z, expected, 10) == 0 && mpz_cmp(value, z) == 0;
    mpz_clear(z);
    return equal;
}

typedef struct {
    const char *name;
    const char *args[6];
    const char *g, *D, *tau, *s0, *T, *delta;
    const char *lo, *hi, *first, *last, *count;
    int empty, square;
} CheckCase;

/* Check the defining inequality and candidate statement, not just formulas. */
static int check_definition(const BudgetWindow *w)
{
    mpz_t x, polynomial, scalar, t, index;
    unsigned long d;
    int ok = 1;
    mpz_inits(x, polynomial, scalar, t, index, NULL);
    for (d = 1; d <= 64 && ok; ++d) {
        int inside, negative, same_residue;
        mpz_set_ui(x, d);
        mpz_mul(polynomial, x, x);
        mpz_mul(polynomial, polynomial, w->b);
        mpz_submul(polynomial, w->T, x);
        mpz_addmul(polynomial, w->a, w->N);
        negative = mpz_sgn(polynomial) < 0;
        inside = !w->interval_empty && mpz_cmp(x, w->lo) >= 0
                 && mpz_cmp(x, w->hi) <= 0;
        if (inside != negative) {
            ok = 0;
            break;
        }
        mpz_sub(t, x, w->r);
        same_residue = mpz_divisible_p(t, w->m);
        if (!same_residue || !mpz_divisible_p(w->N, x))
            continue;
        mpz_divexact(scalar, w->N, x);
        mpz_mul(scalar, scalar, w->a);
        mpz_addmul(scalar, w->b, x);
        mpz_sub(t, scalar, w->tau);
        if (!mpz_divisible_p(t, w->D)) {
            ok = 0;
            break;
        }
        if (inside) {
            mpz_sub(t, scalar, w->s0);
            if (!mpz_divisible_p(t, w->D)) {
                ok = 0;
                break;
            }
            mpz_divexact(index, t, w->D);
            if (mpz_sgn(index) < 0 || mpz_cmp(index, w->K) >= 0)
                ok = 0;
        }
    }
    mpz_clears(x, polynomial, scalar, t, index, NULL);
    return ok;
}

static int load_arguments(BudgetWindow *w, const char *const values[6])
{
    return parse_decimal(w->N, values[0]) && parse_decimal(w->a, values[1])
           && parse_decimal(w->b, values[2]) && parse_decimal(w->m, values[3])
           && parse_decimal(w->r, values[4]) && parse_decimal(w->K, values[5]);
}

static int run_checks(void)
{
    static const CheckCase cases[] = {
        {"m1_square_boundary", {"77", "1", "1", "1", "0", "0"},
         "1", "1", "0", "18", "18", "16",
         "8", "10", "8", "10", "3", 0, 1},
        {"partial_lift_zero_budget", {"143", "1", "1", "8", "1", "0"},
         "2", "16", "0", "32", "32", "452",
         "6", "26", "9", "25", "3", 0, 0},
        {"one_candidate", {"143", "1", "1", "8", "3", "1"},
         "2", "16", "8", "24", "40", "1028",
         "4", "36", "11", "35", "4", 0, 0},
        {"one_failed_scalar_window", {"143", "1", "1", "8", "1", "1"},
         "2", "16", "0", "32", "48", "1732",
         "4", "44", "9", "41", "5", 0, 0},
        {"equal_minimum", {"144", "1", "1", "1", "0", "0"},
         "1", "1", "0", "24", "24", "0",
         NULL, NULL, NULL, NULL, "0", 1, 1},
        {"no_integer_in_real_window", {"2", "1", "100", "1", "0", "0"},
         "1", "1", "0", "29", "29", "41",
         NULL, NULL, NULL, NULL, "0", 1, 0},
        {"normalized_negative_residue", {"143", "1", "1", "8", "-5", "1"},
         "2", "16", "8", "24", "40", "1028",
         "4", "36", "11", "35", "4", 0, 0},
        {"nonsquare_boundary", {"77", "1", "1", "1", "0", "1"},
         "1", "1", "0", "18", "19", "53",
         "6", "13", "6", "13", "8", 0, 0}
    };
    static const char *invalid[][6] = {
        {"1", "1", "1", "1", "0", "0"},
        {"143", "0", "1", "1", "0", "0"},
        {"143", "1", "0", "1", "0", "0"},
        {"143", "1", "1", "0", "0", "0"},
        {"143", "1", "1", "1", "0", "-1"},
        {"143", "1", "1", "11", "1", "0"},
        {"143", "1", "1", "8", "2", "0"}
    };
    BudgetWindow w;
    size_t i;
    int ok;
    const char *error;
    window_init(&w);
    for (i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        const CheckCase *c = &cases[i];
        ok = load_arguments(&w, c->args);
        error = ok ? validate_inputs(&w) : "check_parse_error";
        if (error == NULL)
            error = plan_window(&w);
        ok = error == NULL;
        if (ok) {
            ok = equal_decimal(w.g, c->g) && equal_decimal(w.D, c->D)
                 && equal_decimal(w.tau, c->tau) && equal_decimal(w.s0, c->s0)
                 && equal_decimal(w.T, c->T) && equal_decimal(w.delta, c->delta)
                 && equal_decimal(w.ap_count, c->count)
                 && w.interval_empty == c->empty && w.delta_square == c->square;
            if (ok && !c->empty)
                ok = equal_decimal(w.lo, c->lo) && equal_decimal(w.hi, c->hi)
                     && equal_decimal(w.ap_first, c->first)
                     && equal_decimal(w.ap_last, c->last) && !w.ap_empty;
            if (ok && c->empty)
                ok = w.ap_empty;
            if (ok)
                ok = check_definition(&w);
        }
        if (!ok) {
            fprintf(stderr, "budget_window check failed: %s\n", c->name);
            window_clear(&w);
            return 1;
        }
    }
    for (i = 0; i < sizeof(invalid) / sizeof(invalid[0]); ++i) {
        if (!load_arguments(&w, invalid[i]) || validate_inputs(&w) == NULL) {
            fprintf(stderr, "budget_window invalid-input check failed: %zu\n", i);
            window_clear(&w);
            return 1;
        }
    }
    /* K is arbitrary precision, including values beyond uint64_t. */
    {
        static const char *large_budget[6] = {
            "77", "1", "1", "1", "0", "18446744073709551616"
        };
        if (!load_arguments(&w, large_budget) || validate_inputs(&w) != NULL
            || plan_window(&w) != NULL
            || !equal_decimal(w.T, "18446744073709551634")) {
            fprintf(stderr, "budget_window large-budget check failed\n");
            window_clear(&w);
            return 1;
        }
    }
    if (parse_decimal(w.N, "") || parse_decimal(w.N, "-")
        || parse_decimal(w.N, "1e3") || parse_decimal(w.N, "1 2")
        || parse_decimal(w.N, "0x10")) {
        fprintf(stderr, "budget_window decimal-parser check failed\n");
        window_clear(&w);
        return 1;
    }
    window_clear(&w);
    printf("{\"schema\":\"%s\",\"status\":\"ok\","
           "\"exact_window_cases\":8,\"invalid_input_cases\":7,"
           "\"large_budget_check\":true,\"decimal_parser_check\":true}\n",
           SCHEMA);
    return 0;
}

static void usage(FILE *stream)
{
    fprintf(stream,
            "Usage: budget_window N a b m r K\n"
            "       budget_window --check\n"
            "Plans F(x)=a*N/x+b*x on x=r (mod m).\n"
            "Requires N>=2, a,b,m>0, K>=0, gcd(N,m)=gcd(r,m)=1.\n"
            "Signed r is normalized; m=1,r=0 is valid.\n"
            "At most 65536 decimal digits per argument; K is not enumerated.\n"
            "Outputs JSON only for plans, with big integers as strings.\n"
            "The reported domain is all positive integer x; no factor search\n"
            "or nontrivial-factor clipping is performed.\n");
}

int main(int argc, char **argv)
{
    static const char *names[6] = {"N", "a", "b", "m", "r", "K"};
    BudgetWindow w;
    mpz_ptr fields[6];
    const char *error;
    int i;
    if (argc == 2 && strcmp(argv[1], "--check") == 0)
        return run_checks();
    if (argc == 2 && (strcmp(argv[1], "--help") == 0
                      || strcmp(argv[1], "-h") == 0)) {
        usage(stdout);
        return 0;
    }
    if (argc != 7) {
        usage(stderr);
        printf("{\"schema\":\"%s\",\"status\":\"error\","
               "\"error\":\"expected_six_decimal_arguments\"}\n", SCHEMA);
        return 2;
    }
    window_init(&w);
    fields[0] = w.N;
    fields[1] = w.a;
    fields[2] = w.b;
    fields[3] = w.m;
    fields[4] = w.r;
    fields[5] = w.K;
    for (i = 0; i < 6; ++i) {
        if (!parse_decimal(fields[i], argv[i + 1])) {
            printf("{\"schema\":\"%s\",\"status\":\"error\","
                   "\"error\":\"invalid_or_oversized_decimal\","
                   "\"argument\":\"%s\"}\n", SCHEMA, names[i]);
            window_clear(&w);
            return 2;
        }
    }
    error = validate_inputs(&w);
    if (error == NULL)
        error = plan_window(&w);
    if (error != NULL) {
        printf("{\"schema\":\"%s\",\"status\":\"error\","
               "\"error\":\"%s\"}\n", SCHEMA, error);
        window_clear(&w);
        return 2;
    }
    print_window(&w);
    window_clear(&w);
    return ferror(stdout) ? 3 : 0;
}
