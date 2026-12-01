#include "candidate_location.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t assertions = 0;
static uint64_t lift_cases = 0, envelope_cases = 0;
static uint64_t window_cases = 0, hilo_cases = 0;

#define CHECK(condition) do { \
    ++assertions; \
    if (!(condition)) { \
        fprintf(stderr, "check failed at %s:%d: %s\n", __FILE__, __LINE__, #condition); \
        exit(1); \
    } \
} while (0)

static unsigned int gcd_ref(unsigned int a, unsigned int b) {
    while (b) { unsigned int r = a % b; a = b; b = r; }
    return a;
}

static unsigned int inverse_ref(unsigned int a, unsigned int modulus) {
    if (modulus == 1) return 0;
    int64_t t = 0, nt = 1, r = modulus, nr = a;
    while (nr) {
        int64_t q = r / nr;
        int64_t tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    CHECK(r == 1);
    t %= modulus;
    if (t < 0) t += modulus;
    return (unsigned int)t;
}

static void test_local_lift_images(void) {
    mpz_t n, low, high;
    mpz_inits(n, low, high, NULL);
    mpz_set_ui(low, 2);
    cl_plan plan;
    cl_plan_init(&plan);
    for (unsigned int m = 1; m <= 12; ++m) {
        unsigned int modulus2 = m * m;
        for (unsigned int nr = 0; nr < m; ++nr) {
            if (gcd_ref(nr, m) != 1) continue;
            unsigned int value = 1000 * m + nr;
            mpz_set_ui(n, value);
            mpz_set_ui(high, value - 1);
            for (unsigned int r = 0; r < m; ++r) {
                if (gcd_ref(r, m) != 1) continue;
                for (unsigned int a = 1; a <= 4; ++a) {
                    for (unsigned int b = 1; b <= 4; ++b) {
                        CHECK(cl_plan_weight(n, low, high, m, r, a, b, &plan) == CL_PLAN_OK);
                        unsigned int stride = (unsigned int)mpz_get_ui(plan.stride);
                        unsigned int tau = (unsigned int)mpz_get_ui(plan.residue_sum);
                        unsigned char seen[144] = {0};
                        for (unsigned int t = 0; t < m; ++t) {
                            unsigned int x = r + m*t;
                            unsigned int y = modulus2 == 1 ? 0 :
                                (unsigned int)(((uint64_t)value * inverse_ref(x, modulus2)) % modulus2);
                            seen[(a*y + b*x) % modulus2] = 1;
                        }
                        unsigned int count = 0;
                        for (unsigned int s = 0; s < modulus2; ++s) {
                            CHECK(seen[s] == (unsigned char)(s % stride == tau));
                            count += seen[s];
                        }
                        CHECK(count == m / plan.lift_gcd);
                        ++lift_cases;
                    }
                }
            }
        }
    }
    cl_plan_clear(&plan);
    mpz_clears(n, low, high, NULL);
}

static void test_ap_extrema(void) {
    mpz_t n, low, high;
    mpz_inits(n, low, high, NULL);
    cl_plan plan;
    cl_plan_init(&plan);
    for (unsigned int value = 37; value <= 181; value += 9) {
        unsigned int lo = 2 + value % 4;
        unsigned int hi = lo + 22;
        mpz_set_ui(n, value); mpz_set_ui(low, lo); mpz_set_ui(high, hi);
        for (unsigned int m = 1; m <= 7; ++m) {
            if (gcd_ref(value, m) != 1) continue;
            for (unsigned int r = 0; r < m; ++r) {
                if (gcd_ref(r, m) != 1) continue;
                for (unsigned int a = 1; a <= 4; ++a) {
                    for (unsigned int b = 1; b <= 4; ++b) {
                        unsigned int first = 0, last = 0;
                        uint64_t min_num = 0, min_den = 1, max_num = 0, max_den = 1;
                        for (unsigned int x = lo; x <= hi; ++x) {
                            if (x % m != r) continue;
                            uint64_t numerator = a*value + b*x*x;
                            if (first == 0) {
                                first = x;
                                min_num = max_num = numerator;
                                min_den = max_den = x;
                            }
                            if (numerator * min_den < min_num * x) {
                                min_num = numerator; min_den = x;
                            }
                            if (numerator * max_den > max_num * x) {
                                max_num = numerator; max_den = x;
                            }
                            last = x;
                        }
                        cl_plan_status status = cl_plan_weight(n, low, high, m, r, a, b, &plan);
                        if (first == 0) {
                            CHECK(status == CL_PLAN_NO_POINTS);
                            continue;
                        }
                        CHECK(status == CL_PLAN_OK);
                        CHECK(mpz_cmp_ui(plan.first_x, first) == 0);
                        CHECK(mpz_cmp_ui(plan.last_x, last) == 0);
                        unsigned long expected_low = (unsigned long)((min_num + min_den - 1) / min_den);
                        unsigned long expected_high = (unsigned long)(max_num / max_den);
                        CHECK(mpz_cmp_ui(plan.lower_sum, expected_low) == 0);
                        CHECK(mpz_cmp_ui(plan.upper_sum, expected_high) == 0);
                        unsigned long stride = mpz_get_ui(plan.stride);
                        unsigned long tau = mpz_get_ui(plan.residue_sum);
                        unsigned long count = 0;
                        for (unsigned long s = expected_low; s <= expected_high; ++s)
                            if (s % stride == tau) ++count;
                        CHECK(mpz_cmp_ui(plan.candidate_count, count) == 0);
                        ++envelope_cases;
                    }
                }
            }
        }
    }
    /* Critical point lies strictly between eligible x=2 and x=5. */
    mpz_set_ui(n, 77); mpz_set_ui(low, 2); mpz_set_ui(high, 5);
    CHECK(cl_plan_weight(n, low, high, 3, 2, 1, 8, &plan) == CL_PLAN_OK);
    CHECK(mpz_cmp_ui(plan.lower_sum, 55) == 0);
    CHECK(mpz_cmp_ui(plan.upper_sum, 55) == 0);
    CHECK(mpz_cmp_ui(plan.stride, 9) == 0);
    CHECK(mpz_cmp_ui(plan.residue_sum, 5) == 0);
    CHECK(mpz_sgn(plan.candidate_count) == 0);
    /* Exact square critical point x=7 is itself eligible. */
    mpz_set_ui(low, 4); mpz_set_ui(high, 10);
    CHECK(cl_plan_weight(n, low, high, 3, 1, 7, 11, &plan) == CL_PLAN_OK);
    CHECK(mpz_cmp_ui(plan.lower_sum, 154) == 0);
    cl_plan_clear(&plan);
    mpz_clears(n, low, high, NULL);
}

static void check_factor_product(unsigned long value, const cl_result *r) {
    mpz_t product;
    mpz_init(product);
    CHECK(mpz_cmp_ui(r->factor_low, 1) > 0);
    CHECK(mpz_cmp(r->factor_low, r->factor_high) <= 0);
    mpz_mul(product, r->factor_low, r->factor_high);
    CHECK(mpz_cmp_ui(product, value) == 0);
    mpz_clear(product);
}

static void test_complete_windows(void) {
    const unsigned int moduli[] = {1, 4, 5, 12};
    cl_budget budget = {50000, 50000};
    cl_result result;
    cl_result_init(&result);
    mpz_t n, low, high;
    mpz_inits(n, low, high, NULL);
    for (unsigned int value = 17; value <= 181; ++value) {
        mpz_set_ui(n, value);
        for (unsigned int kind = 0; kind < 3; ++kind) {
            unsigned int lo = kind == 2 ? value / 3 : 2;
            if (lo < 2) lo = 2;
            unsigned int hi = kind == 0 ? value-1 : kind == 1 ? 10 : lo+4;
            if (hi >= value) hi = value-1;
            mpz_set_ui(low, lo); mpz_set_ui(high, hi);
            int has_divisor = 0;
            for (unsigned int d = lo; d <= hi; ++d)
                if (value % d == 0) has_divisor = 1;
            for (unsigned int k = 0; k < sizeof(moduli)/sizeof(moduli[0]); ++k) {
                unsigned int m = moduli[k];
                unsigned int g = gcd_ref(value, m);
                cl_status status = cl_search_window(n, low, high, m, 3, &budget, &result);
                if ((g > 1 && g < value) || has_divisor) {
                    CHECK(status == CL_FACTOR);
                    check_factor_product(value, &result);
                    if (g == 1) {
                        unsigned long p = mpz_get_ui(result.factor_low);
                        unsigned long q = mpz_get_ui(result.factor_high);
                        CHECK((lo <= p && p <= hi) || (lo <= q && q <= hi));
                    }
                } else CHECK(status == CL_EMPTY);
                CHECK(result.counts.plan_steps <= budget.max_plan_steps);
                CHECK(result.counts.candidates <= budget.max_candidates);
                CHECK(result.counts.plan_steps == result.counts.residue_labels + result.counts.weight_pairs);
                ++window_cases;
            }
        }
    }
    cl_result_clear(&result);
    mpz_clears(n, low, high, NULL);
}

static void test_examples_and_limits(void) {
    mpz_t n, low, high, row;
    mpz_inits(n, low, high, row, NULL);
    cl_budget full = {100000, 100000};
    cl_result result;
    cl_result_init(&result);
    cl_plan plan;
    cl_plan_init(&plan);

    /* Partial stationarity beats every full-stationary primitive weight in
     * this public 1..8 box, while preserving the actual factor in the branch.
     */
    mpz_set_ui(n, 1022117); mpz_set_ui(low, 900); mpz_set_ui(high, 1010);
    CHECK(cl_search_window(n, low, high, 12, 8, &full, &result) == CL_FACTOR);
    CHECK(result.plan.a == 1 && result.plan.b == 1);
    CHECK(result.plan.lift_gcd == 4);
    CHECK(mpz_cmp_ui(result.plan.stride, 48) == 0);
    CHECK(mpz_cmp_ui(result.plan.residue_sum, 6) == 0);
    CHECK(mpz_cmp_ui(result.plan.candidate_count, 1) == 0);
    CHECK(result.counts.candidates == 1);
    CHECK(mpz_cmp_ui(result.factor_low, 1009) == 0);
    CHECK(mpz_cmp_ui(result.factor_high, 1013) == 0);
    unsigned int full_stationary = 0;
    for (unsigned int a = 1; a <= 8; ++a) {
        for (unsigned int b = 1; b <= 8; ++b) {
            if (gcd_ref(a, b) != 1) continue;
            CHECK(cl_plan_weight(n, low, high, 12, 1, a, b, &plan) == CL_PLAN_OK);
            CHECK(mpz_cmp_ui(plan.candidate_count, 1) >= 0);
            if (plan.lift_gcd == 12) {
                ++full_stationary;
                CHECK(mpz_cmp_ui(plan.candidate_count, 1) > 0);
            }
        }
    }
    CHECK(full_stationary == 2);

    /* Both quadratic roots, and the discriminant-zero branch. */
    mpz_set_ui(n, 77); mpz_set_ui(low, 7); mpz_set_ui(high, 7);
    CHECK(cl_search_window(n, low, high, 1, 1, &full, &result) == CL_FACTOR);
    CHECK(result.counts.root_divisibility_tests == 1);
    mpz_set_ui(low, 11); mpz_set_ui(high, 11);
    CHECK(cl_search_window(n, low, high, 1, 1, &full, &result) == CL_FACTOR);
    CHECK(result.counts.root_divisibility_tests == 2);
    mpz_set_ui(n, 18); mpz_set_ui(low, 2); mpz_set_ui(high, 5);
    CHECK(cl_search_window(n, low, high, 1, 2, &full, &result) == CL_FACTOR);
    CHECK(result.plan.a == 1 && result.plan.b == 2);
    CHECK(result.counts.root_divisibility_tests == 1);
    CHECK(mpz_cmp_ui(result.factor_low, 3) == 0);
    /* A square discriminant can give nonintegral/out-of-window roots. */
    mpz_set_ui(n, 35); mpz_set_ui(low, 2); mpz_set_ui(high, 4);
    CHECK(cl_search_window(n, low, high, 1, 2, &full, &result) == CL_EMPTY);
    CHECK(result.plan.a == 1 && result.plan.b == 2);
    CHECK(result.counts.root_divisibility_tests >= 2);

    mpz_set_ui(n, 77); mpz_set_ui(low, 7); mpz_set_ui(high, 7);
    cl_budget no_plan = {0, 100};
    CHECK(cl_search_window(n, low, high, 1, 1, &no_plan, &result) == CL_LIMIT);
    CHECK(result.counts.plan_steps == 0 && result.counts.candidates == 0);
    cl_budget partial_plan = {1, 100};
    CHECK(cl_search_window(n, low, high, 1, 1, &partial_plan, &result) == CL_LIMIT);
    CHECK(result.counts.plan_steps == 1 && !result.has_plan);
    cl_budget no_candidates = {1000, 0};
    CHECK(cl_search_window(n, low, high, 1, 1, &no_candidates, &result) == CL_LIMIT);
    CHECK(result.has_plan && result.has_next_sum);
    CHECK(mpz_cmp_ui(result.next_sum, 18) == 0);
    cl_budget exact_budget = {2, 1};
    CHECK(cl_search_window(n, low, high, 1, 1, &exact_budget, &result) == CL_FACTOR);
    CHECK(result.counts.plan_steps == 2 && result.counts.candidates == 1);
    cl_budget maximum_safe_budget = {2, CL_MAX_CANDIDATES};
    CHECK(cl_search_window(n, low, high, 1, 1, &maximum_safe_budget, &result) == CL_FACTOR);
    cl_budget unsafe_budget = {2, CL_MAX_CANDIDATES+1};
    CHECK(cl_search_window(n, low, high, 1, 1, &unsafe_budget, &result) == CL_INVALID);
    CHECK(!strcmp(result.reason, "candidate_budget_exceeds_counter_safe_limit"));
    CHECK(result.counts.plan_steps == 0 && result.counts.candidates == 0);
    mpz_set_ui(row, 7);
    CHECK(cl_hilo(n, row, 1, 1, &maximum_safe_budget, &result) == CL_FACTOR);
    CHECK(cl_hilo(n, row, 1, 1, &unsafe_budget, &result) == CL_INVALID);
    CHECK(!strcmp(result.reason, "candidate_budget_exceeds_counter_safe_limit"));
    unsafe_budget.max_candidates = UINT64_MAX;
    CHECK(cl_search_window(n, low, high, 1, 1, &unsafe_budget, &result) == CL_INVALID);

    /* A zero-candidate proof is still possible with candidate budget zero. */
    mpz_set_ui(low, 2); mpz_set_ui(high, 5);
    CHECK(cl_search_window(n, low, high, 3, 8, &no_candidates, &result) == CL_EMPTY);
    CHECK(result.counts.candidates == 0);

    /* A proper modulus gcd is independently verified, even outside a window. */
    mpz_set_ui(low, 2); mpz_set_ui(high, 3);
    CHECK(cl_search_window(n, low, high, 7, 1, &no_plan, &result) == CL_FACTOR);
    CHECK(!strcmp(result.reason, "proper_modulus_gcd"));
    CHECK(cl_search_window(n, low, high, 77, 1, &full, &result) == CL_INVALID);
    CHECK(cl_search_window(n, low, high, 0, 1, &full, &result) == CL_INVALID);
    CHECK(cl_search_window(n, low, high, CL_MAX_MODULUS+1, 1, &full, &result) == CL_INVALID);
    CHECK(cl_search_window(n, low, high, 1, 0, &full, &result) == CL_INVALID);
    CHECK(cl_search_window(n, low, high, 1, CL_MAX_WEIGHT+1, &full, &result) == CL_INVALID);
    CHECK(cl_search_window(n, low, high, 1, 1, NULL, &result) == CL_INVALID);
    mpz_set_ui(low, 1);
    CHECK(cl_search_window(n, low, high, 7, 1, &full, &result) == CL_INVALID);
    mpz_set_ui(low, 3); mpz_set_ui(high, 2);
    CHECK(cl_search_window(n, low, high, 1, 1, &full, &result) == CL_INVALID);
    mpz_set_ui(low, 2); mpz_set(high, n);
    CHECK(cl_search_window(n, low, high, 1, 1, &full, &result) == CL_INVALID);

    /* No float conversion or fixed-width truncation: one exact large window. */
    mpz_ui_pow_ui(low, 2, 300);
    mpz_add_ui(low, low, 123);
    mpz_add_ui(high, low, 2);
    mpz_mul(n, low, high);
    mpz_set(high, low);
    CHECK(cl_search_window(n, low, high, 1, 1, &exact_budget, &result) == CL_FACTOR);
    mpz_mul(row, result.factor_low, result.factor_high);
    CHECK(mpz_cmp(row, n) == 0);
    /* Candidate counts stay arbitrary-precision even when enumeration is capped. */
    mpz_set_ui(low, 2);
    mpz_sub_ui(high, n, 1);
    CHECK(cl_search_window(n, low, high, 1, 1, &no_candidates, &result) == CL_LIMIT);
    mpz_ui_pow_ui(row, 2, 64);
    CHECK(mpz_cmp(result.plan.candidate_count, row) > 0);
    CHECK(result.counts.candidates == 0 && result.has_next_sum);

    /* The maximum allowed modulus has a lift stride that exceeds uint32_t. */
    mpz_set_ui(low, 65537);
    mpz_set(high, low);
    mpz_mul(n, low, low);
    CHECK(cl_plan_weight(n, low, high, CL_MAX_MODULUS, 1, 1, 1, &plan) == CL_PLAN_OK);
    mpz_ui_pow_ui(row, 2, 32);
    CHECK(mpz_cmp(plan.stride, row) == 0);
    CHECK(plan.lift_gcd == CL_MAX_MODULUS);
    CHECK(mpz_cmp_ui(plan.residue_sum, 131074) == 0);
    cl_budget modulus_boundary_budget = {3, 1};
    CHECK(cl_search_window(n, low, high, CL_MAX_MODULUS, 1,
                           &modulus_boundary_budget, &result) == CL_FACTOR);
    CHECK(result.counts.plan_steps == 3 && result.counts.candidates == 1);
    CHECK(mpz_cmp_ui(result.factor_low, 65537) == 0);
    CHECK(mpz_cmp(result.factor_low, result.factor_high) == 0);

    mpz_set_ui(n, 77); mpz_set_ui(row, 15);
    CHECK(cl_hilo(n, row, 1, 2, &no_plan, &result) == CL_LIMIT);
    CHECK(result.direction == CL_NO_DIRECTION);
    CHECK(cl_hilo(n, row, 1, 2, &no_candidates, &result) == CL_LIMIT);
    CHECK(result.direction == CL_NO_DIRECTION);
    mpz_set_ui(n, 25);
    CHECK(cl_hilo(n, row, 1, 2, &full, &result) == CL_INVALID);
    mpz_set_ui(n, 22);
    CHECK(cl_hilo(n, row, 1, 2, &full, &result) == CL_INVALID);

    cl_plan_clear(&plan);
    cl_result_clear(&result);
    mpz_clears(n, low, high, row, NULL);
}

static void test_all_small_semiprime_cuts(void) {
    const unsigned long primes[] = {3, 5, 7, 11, 13, 17, 19, 23};
    cl_budget budget = {100000, 100000};
    cl_result result;
    cl_result_init(&result);
    mpz_t n, row;
    mpz_inits(n, row, NULL);
    for (unsigned int i = 0; i < sizeof(primes)/sizeof(primes[0]); ++i) {
        for (unsigned int j = i+1; j < sizeof(primes)/sizeof(primes[0]); ++j) {
            unsigned long value = primes[i] * primes[j];
            mpz_set_ui(n, value);
            for (unsigned long cut = 0; cut <= value/3 + 1; ++cut) {
                mpz_set_ui(row, cut);
                cl_status status = cl_hilo(n, row, 12, 3, &budget, &result);
                CHECK(status == CL_FACTOR || status == CL_EMPTY);
                cl_direction expected = primes[j] > cut ? CL_HIGHER :
                                        primes[j] < cut ? CL_LOWER : CL_EQUAL;
                CHECK(result.direction == expected);
                if (status == CL_FACTOR) check_factor_product(value, &result);
                CHECK(result.counts.plan_steps <= budget.max_plan_steps);
                CHECK(result.counts.candidates <= budget.max_candidates);
                ++hilo_cases;
            }
        }
    }
    cl_result_clear(&result);
    mpz_clears(n, row, NULL);
}

int main(void) {
    test_local_lift_images();
    test_ap_extrema();
    test_complete_windows();
    test_examples_and_limits();
    test_all_small_semiprime_cuts();
    printf("{\"status\":\"passed\",\"assertions\":%" PRIu64
           ",\"exact_lift_images\":%" PRIu64
           ",\"enumerated_ap_envelopes\":%" PRIu64
           ",\"complete_window_checks\":%" PRIu64
           ",\"semiprime_cut_checks\":%" PRIu64
           ",\"performance_measured\":false}\n",
           assertions, lift_cases, envelope_cases, window_cases, hilo_cases);
    return 0;
}
