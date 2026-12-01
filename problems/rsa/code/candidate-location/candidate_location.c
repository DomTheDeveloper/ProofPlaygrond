#include "candidate_location.h"

#include <string.h>

static uint32_t gcd_small(uint32_t a, uint32_t b) {
    while (b != 0) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

void cl_plan_init(cl_plan *p) {
    p->a = p->b = 0;
    p->modulus = p->residue = p->lift_gcd = 0;
    mpz_inits(p->first_x, p->last_x, p->lower_sum, p->upper_sum,
              p->stride, p->residue_sum, p->first_sum, p->last_sum,
              p->candidate_count, NULL);
}

void cl_plan_clear(cl_plan *p) {
    mpz_clears(p->first_x, p->last_x, p->lower_sum, p->upper_sum,
               p->stride, p->residue_sum, p->first_sum, p->last_sum,
               p->candidate_count, NULL);
}

static void reset_plan(cl_plan *p) {
    p->a = p->b = 0;
    p->modulus = p->residue = p->lift_gcd = 0;
    mpz_set_ui(p->first_x, 0);
    mpz_set_ui(p->last_x, 0);
    mpz_set_ui(p->lower_sum, 0);
    mpz_set_ui(p->upper_sum, 0);
    mpz_set_ui(p->stride, 0);
    mpz_set_ui(p->residue_sum, 0);
    mpz_set_ui(p->first_sum, 0);
    mpz_set_ui(p->last_sum, 0);
    mpz_set_ui(p->candidate_count, 0);
}

static void copy_plan(cl_plan *out, const cl_plan *in) {
    out->a = in->a;
    out->b = in->b;
    out->modulus = in->modulus;
    out->residue = in->residue;
    out->lift_gcd = in->lift_gcd;
    mpz_set(out->first_x, in->first_x);
    mpz_set(out->last_x, in->last_x);
    mpz_set(out->lower_sum, in->lower_sum);
    mpz_set(out->upper_sum, in->upper_sum);
    mpz_set(out->stride, in->stride);
    mpz_set(out->residue_sum, in->residue_sum);
    mpz_set(out->first_sum, in->first_sum);
    mpz_set(out->last_sum, in->last_sum);
    mpz_set(out->candidate_count, in->candidate_count);
}

void cl_result_init(cl_result *r) {
    memset(&r->counts, 0, sizeof(r->counts));
    r->status = CL_INVALID;
    r->direction = CL_NO_DIRECTION;
    r->reason = "not_run";
    r->next_residue = 0;
    r->has_plan = r->has_next_sum = 0;
    mpz_inits(r->factor_low, r->factor_high, r->searched_low,
              r->searched_high, r->next_sum, NULL);
    cl_plan_init(&r->plan);
}

void cl_result_clear(cl_result *r) {
    mpz_clears(r->factor_low, r->factor_high, r->searched_low,
               r->searched_high, r->next_sum, NULL);
    cl_plan_clear(&r->plan);
}

static void reset_result(cl_result *r) {
    memset(&r->counts, 0, sizeof(r->counts));
    r->status = CL_INVALID;
    r->direction = CL_NO_DIRECTION;
    r->reason = "not_run";
    r->next_residue = 0;
    r->has_plan = r->has_next_sum = 0;
    mpz_set_ui(r->factor_low, 0);
    mpz_set_ui(r->factor_high, 0);
    mpz_set_ui(r->searched_low, 0);
    mpz_set_ui(r->searched_high, 0);
    mpz_set_ui(r->next_sum, 0);
    reset_plan(&r->plan);
}

static int valid_config(uint32_t m, unsigned int w, const cl_budget *budget) {
    return budget != NULL && m >= 1 && m <= CL_MAX_MODULUS &&
           w >= 1 && w <= CL_MAX_WEIGHT &&
           budget->max_candidates <= CL_MAX_CANDIDATES;
}

static int valid_window(const mpz_t n, const mpz_t low, const mpz_t high) {
    return mpz_cmp_ui(n, 2) >= 0 && mpz_cmp_ui(low, 2) >= 0 &&
           mpz_cmp(low, high) <= 0 && mpz_cmp(high, n) < 0;
}

/* First and last values congruent to r mod m in the inclusive interval. */
static int branch_endpoints(const mpz_t low, const mpz_t high,
                            uint32_t m, uint32_t r,
                            mpz_t first, mpz_t last) {
    uint32_t low_mod = (uint32_t)mpz_fdiv_ui(low, m);
    uint32_t high_mod = (uint32_t)mpz_fdiv_ui(high, m);
    uint32_t add = (r + m - low_mod) % m;
    uint32_t sub = (high_mod + m - r) % m;
    mpz_add_ui(first, low, add);
    mpz_sub_ui(last, high, sub);
    return mpz_cmp(first, last) <= 0;
}

static void value_numerator(mpz_t numerator, const mpz_t an,
                             unsigned int b, const mpz_t x) {
    mpz_mul(numerator, x, x);
    mpz_mul_ui(numerator, numerator, b);
    mpz_add(numerator, numerator, an);
}

/* Compare numerator1/x1 with numerator2/x2; all denominators are positive. */
static int compare_values(const mpz_t numerator1, const mpz_t x1,
                           const mpz_t numerator2, const mpz_t x2,
                           mpz_t scratch1, mpz_t scratch2) {
    mpz_mul(scratch1, numerator1, x2);
    mpz_mul(scratch2, numerator2, x1);
    return mpz_cmp(scratch1, scratch2);
}

static void clamp_index(mpz_t value, const mpz_t maximum) {
    if (mpz_sgn(value) < 0) mpz_set_ui(value, 0);
    else if (mpz_cmp(value, maximum) > 0) mpz_set(value, maximum);
}

/* The minimum over the AP is at one of the two neighbors of sqrt(aN/b).
 * Convexity puts the maximum at an endpoint. All comparisons are rational.
 */
static void ap_envelope(const mpz_t n, unsigned int a, unsigned int b,
                        uint32_t m, const mpz_t first, const mpz_t last,
                        mpz_t lower, mpz_t upper) {
    mpz_t an, t, k0, k1, kmax, x0, x1, v0, v1, scratch1, scratch2;
    mpz_inits(an, t, k0, k1, kmax, x0, x1, v0, v1, scratch1, scratch2, NULL);
    mpz_mul_ui(an, n, a);
    mpz_fdiv_q_ui(t, an, b);
    mpz_sqrt(t, t);
    mpz_sub(k0, t, first);
    mpz_fdiv_q_ui(k0, k0, m);
    mpz_add_ui(k1, k0, 1);
    mpz_sub(kmax, last, first);
    mpz_fdiv_q_ui(kmax, kmax, m);
    clamp_index(k0, kmax);
    clamp_index(k1, kmax);
    mpz_mul_ui(x0, k0, m);
    mpz_add(x0, x0, first);
    mpz_mul_ui(x1, k1, m);
    mpz_add(x1, x1, first);
    value_numerator(v0, an, b, x0);
    value_numerator(v1, an, b, x1);
    if (compare_values(v0, x0, v1, x1, scratch1, scratch2) <= 0)
        mpz_cdiv_q(lower, v0, x0);
    else
        mpz_cdiv_q(lower, v1, x1);

    value_numerator(v0, an, b, first);
    value_numerator(v1, an, b, last);
    if (compare_values(v0, first, v1, last, scratch1, scratch2) >= 0)
        mpz_fdiv_q(upper, v0, first);
    else
        mpz_fdiv_q(upper, v1, last);
    mpz_clears(an, t, k0, k1, kmax, x0, x1, v0, v1, scratch1, scratch2, NULL);
}

/* Preconditions have already been checked, and the branch is nonempty. */
static void weight_plan_unchecked(const mpz_t n, const mpz_t first,
                                  const mpz_t last, uint32_t m, uint32_t r,
                                  unsigned int a, unsigned int b, cl_plan *p) {
    mpz_t inverse, temp, quotient;
    mpz_inits(inverse, temp, quotient, NULL);
    p->a = a;
    p->b = b;
    p->modulus = m;
    p->residue = r;
    mpz_set(p->first_x, first);
    mpz_set(p->last_x, last);
    uint64_t rr = ((uint64_t)r * r) % m;
    uint64_t nmod = mpz_fdiv_ui(n, m);
    uint32_t delta = (uint32_t)(((b * rr) % m + m - (a * nmod) % m) % m);
    p->lift_gcd = gcd_small(delta, m);
    mpz_set_ui(p->stride, m);
    mpz_mul_ui(p->stride, p->stride, p->lift_gcd);
    if (mpz_cmp_ui(p->stride, 1) == 0) {
        mpz_set_ui(p->residue_sum, 0);
    } else {
        mpz_set_ui(temp, r);
        /* r is a unit modulo m, hence also modulo m*g with g|m. */
        (void)mpz_invert(inverse, temp, p->stride);
        mpz_mul(temp, n, inverse);
        mpz_mul_ui(temp, temp, a);
        mpz_add_ui(temp, temp, (unsigned long)b * r);
        mpz_mod(p->residue_sum, temp, p->stride);
    }
    ap_envelope(n, a, b, m, first, last, p->lower_sum, p->upper_sum);
    mpz_sub(temp, p->lower_sum, p->residue_sum);
    mpz_cdiv_q(quotient, temp, p->stride);
    mpz_mul(p->first_sum, quotient, p->stride);
    mpz_add(p->first_sum, p->first_sum, p->residue_sum);
    mpz_sub(temp, p->upper_sum, p->residue_sum);
    mpz_fdiv_q(quotient, temp, p->stride);
    mpz_mul(p->last_sum, quotient, p->stride);
    mpz_add(p->last_sum, p->last_sum, p->residue_sum);
    if (mpz_cmp(p->first_sum, p->last_sum) > 0) {
        mpz_set_ui(p->candidate_count, 0);
    } else {
        mpz_sub(temp, p->last_sum, p->first_sum);
        mpz_divexact(quotient, temp, p->stride);
        mpz_add_ui(p->candidate_count, quotient, 1);
    }
    mpz_clears(inverse, temp, quotient, NULL);
}

cl_plan_status cl_plan_weight(const mpz_t n, const mpz_t low, const mpz_t high,
                             uint32_t m, uint32_t r,
                             unsigned int a, unsigned int b, cl_plan *p) {
    reset_plan(p);
    if (!valid_window(n, low, high) || m < 1 || m > CL_MAX_MODULUS ||
        r >= m || gcd_small(r, m) != 1 || a < 1 || b < 1 ||
        a > CL_MAX_WEIGHT || b > CL_MAX_WEIGHT ||
        gcd_small((uint32_t)mpz_fdiv_ui(n, m), m) != 1)
        return CL_PLAN_INVALID;
    if (!branch_endpoints(low, high, m, r, p->first_x, p->last_x))
        return CL_PLAN_NO_POINTS;
    weight_plan_unchecked(n, p->first_x, p->last_x, m, r, a, b, p);
    return CL_PLAN_OK;
}

static int take_plan_step(const cl_budget *budget, cl_counts *counts) {
    if (counts->plan_steps >= budget->max_plan_steps) return 0;
    ++counts->plan_steps;
    return 1;
}

static int verified_factor(const mpz_t n, const mpz_t d, cl_result *out) {
    if (mpz_cmp_ui(d, 1) <= 0 || mpz_cmp(d, n) >= 0) return 0;
    mpz_t q, remainder, product;
    mpz_inits(q, remainder, product, NULL);
    ++out->counts.factor_divisions;
    mpz_tdiv_qr(q, remainder, n, d);
    int found = 0;
    if (mpz_sgn(remainder) == 0 && mpz_cmp_ui(q, 1) > 0) {
        ++out->counts.exact_product_checks;
        mpz_mul(product, d, q);
        if (mpz_cmp(product, n) == 0) {
            if (mpz_cmp(d, q) <= 0) {
                mpz_set(out->factor_low, d);
                mpz_set(out->factor_high, q);
            } else {
                mpz_set(out->factor_low, q);
                mpz_set(out->factor_high, d);
            }
            found = 1;
        }
    }
    mpz_clears(q, remainder, product, NULL);
    return found;
}

/* 1 = factor, 0 = unit modulus, -1 = gcd is N (no proper split). */
static int check_modulus(const mpz_t n, uint32_t m, cl_result *out) {
    mpz_t d, modulus;
    mpz_inits(d, modulus, NULL);
    mpz_set_ui(modulus, m);
    ++out->counts.modulus_gcds;
    mpz_gcd(d, n, modulus);
    int answer = 0;
    if (mpz_cmp_ui(d, 1) > 0)
        answer = verified_factor(n, d, out) ? 1 : -1;
    mpz_clears(d, modulus, NULL);
    return answer;
}

static cl_status finish(cl_result *out, cl_status status, const char *reason) {
    out->status = status;
    out->reason = reason;
    if (status == CL_LIMIT || status == CL_INVALID)
        out->direction = CL_NO_DIRECTION;
    return status;
}

static int choose_plan(const mpz_t n, const mpz_t first, const mpz_t last,
                        uint32_t m, uint32_t r, unsigned int w,
                        const cl_budget *budget, cl_result *out) {
    cl_plan trial;
    cl_plan_init(&trial);
    out->has_plan = 0;
    for (unsigned int a = 1; a <= w; ++a) {
        for (unsigned int b = 1; b <= w; ++b) {
            if (!take_plan_step(budget, &out->counts)) {
                /* A best-so-far row is not a completed optimum certificate. */
                out->has_plan = 0;
                cl_plan_clear(&trial);
                return 0;
            }
            ++out->counts.weight_pairs;
            if (gcd_small(a, b) != 1) continue;
            ++out->counts.weight_evaluations;
            weight_plan_unchecked(n, first, last, m, r, a, b, &trial);
            if (!out->has_plan ||
                mpz_cmp(trial.candidate_count, out->plan.candidate_count) < 0) {
                copy_plan(&out->plan, &trial);
                out->has_plan = 1;
            }
            /* Traversal is lexicographic; the first zero is globally optimal. */
            if (mpz_sgn(out->plan.candidate_count) == 0) {
                ++out->counts.completed_branch_plans;
                cl_plan_clear(&trial);
                return 1;
            }
        }
    }
    ++out->counts.completed_branch_plans;
    cl_plan_clear(&trial);
    return 1;
}

static int decode_sum(const mpz_t n, const mpz_t sum,
                       const cl_plan *plan, cl_result *out,
                       mpz_t discriminant, mpz_t root, mpz_t numerator,
                       mpz_t x, mpz_t scratch) {
    mpz_mul(discriminant, sum, sum);
    mpz_mul_ui(scratch, n, 4UL * plan->a * plan->b);
    mpz_sub(discriminant, discriminant, scratch);
    ++out->counts.discriminant_square_tests;
    if (mpz_sgn(discriminant) < 0 || !mpz_perfect_square_p(discriminant))
        return 0;
    ++out->counts.discriminant_square_roots;
    mpz_sqrt(root, discriminant);
    unsigned long denominator = 2UL * plan->b;
    for (int sign = 0; sign < 2; ++sign) {
        if (sign == 1 && mpz_sgn(root) == 0) break;
        if (sign == 0) mpz_sub(numerator, sum, root);
        else mpz_add(numerator, sum, root);
        ++out->counts.root_divisibility_tests;
        if (!mpz_divisible_ui_p(numerator, denominator)) continue;
        mpz_divexact_ui(x, numerator, denominator);
        if (mpz_cmp(x, plan->first_x) < 0 || mpz_cmp(x, plan->last_x) > 0 ||
            mpz_fdiv_ui(x, plan->modulus) != plan->residue)
            continue;
        if (verified_factor(n, x, out)) return 1;
    }
    return 0;
}

/* All arguments and the modulus precondition have been checked. */
static cl_status search_checked(const mpz_t n, const mpz_t low, const mpz_t high,
                                uint32_t m, unsigned int w,
                                const cl_budget *budget, cl_result *out) {
    mpz_t first, last, sum, discriminant, root, numerator, x, scratch;
    mpz_inits(first, last, sum, discriminant, root, numerator, x, scratch, NULL);
    mpz_set(out->searched_low, low);
    mpz_set(out->searched_high, high);
    cl_status status = CL_EMPTY;
    const char *reason = "all_residue_branches_exhausted";
    for (uint32_t r = 0; r < m; ++r) {
        out->next_residue = r;
        out->has_next_sum = 0;
        out->has_plan = 0;
        if (!take_plan_step(budget, &out->counts)) {
            status = CL_LIMIT;
            reason = "plan_budget";
            break;
        }
        ++out->counts.residue_labels;
        if (gcd_small(r, m) != 1) {
            ++out->counts.nonunit_labels;
            continue;
        }
        if (!branch_endpoints(low, high, m, r, first, last)) {
            ++out->counts.empty_branches;
            continue;
        }
        ++out->counts.eligible_branches;
        if (!choose_plan(n, first, last, m, r, w, budget, out)) {
            status = CL_LIMIT;
            reason = "plan_budget";
            break;
        }
        mpz_set(sum, out->plan.first_sum);
        while (mpz_cmp(sum, out->plan.last_sum) <= 0) {
            if (out->counts.candidates >= budget->max_candidates) {
                mpz_set(out->next_sum, sum);
                out->has_next_sum = 1;
                status = CL_LIMIT;
                reason = "candidate_budget";
                break;
            }
            ++out->counts.candidates;
            if (decode_sum(n, sum, &out->plan, out, discriminant, root,
                           numerator, x, scratch)) {
                status = CL_FACTOR;
                reason = "verified_quadratic_root";
                break;
            }
            mpz_add(sum, sum, out->plan.stride);
        }
        if (status != CL_EMPTY) break;
        ++out->counts.completed_branches;
    }
    mpz_clears(first, last, sum, discriminant, root, numerator, x, scratch, NULL);
    return finish(out, status, reason);
}

cl_status cl_search_window(const mpz_t n, const mpz_t low, const mpz_t high,
                           uint32_t m, unsigned int w,
                           const cl_budget *budget, cl_result *out) {
    reset_result(out);
    if (budget != NULL && budget->max_candidates > CL_MAX_CANDIDATES)
        return finish(out, CL_INVALID, "candidate_budget_exceeds_counter_safe_limit");
    if (!valid_config(m, w, budget) || !valid_window(n, low, high))
        return finish(out, CL_INVALID, "invalid_window_or_configuration");
    int modulus_status = check_modulus(n, m, out);
    if (modulus_status == 1)
        return finish(out, CL_FACTOR, "proper_modulus_gcd");
    if (modulus_status == -1)
        return finish(out, CL_INVALID, "modulus_gcd_equals_input");
    return search_checked(n, low, high, m, w, budget, out);
}

static void direction_from_factor(const mpz_t row, cl_result *out) {
    int comparison = mpz_cmp(out->factor_high, row);
    out->direction = comparison > 0 ? CL_HIGHER :
                     comparison < 0 ? CL_LOWER : CL_EQUAL;
}

cl_status cl_hilo(const mpz_t n, const mpz_t row, uint32_t m,
                  unsigned int w, const cl_budget *budget, cl_result *out) {
    reset_result(out);
    if (budget != NULL && budget->max_candidates > CL_MAX_CANDIDATES)
        return finish(out, CL_INVALID, "candidate_budget_exceeds_counter_safe_limit");
    if (!valid_config(m, w, budget) || mpz_cmp_ui(n, 15) < 0 ||
        mpz_even_p(n) || mpz_perfect_square_p(n))
        return finish(out, CL_INVALID, "requires_odd_distinct_semiprime_promise");

    mpz_t low, high, left_high, right_low, left_size, right_size, quotient, rem;
    mpz_inits(low, high, left_high, right_low, left_size, right_size, quotient, rem, NULL);
    mpz_sqrt(low, n);
    mpz_add_ui(low, low, 1);
    mpz_fdiv_q_ui(high, n, 3);
    cl_status status;
    if (mpz_cmp(low, high) > 0) {
        status = finish(out, CL_INVALID, "empty_promised_larger_factor_domain");
        goto done;
    }
    /* Equality is useful even at the domain endpoint. A smaller divisor R
     * also gives a valid factorization and its actual larger-factor direction.
     */
    if (mpz_cmp_ui(row, 1) > 0 && mpz_cmp(row, n) < 0) {
        ++out->counts.factor_divisions;
        mpz_tdiv_qr(quotient, rem, n, row);
        if (mpz_sgn(rem) == 0 && verified_factor(n, row, out)) {
            direction_from_factor(row, out);
            status = finish(out, CL_FACTOR, "row_is_proper_divisor");
            goto done;
        }
    }
    if (mpz_cmp(row, low) < 0) {
        out->direction = CL_HIGHER;
        status = finish(out, CL_EMPTY, "row_below_larger_factor_domain");
        goto done;
    }
    if (mpz_cmp(row, high) >= 0) {
        out->direction = CL_LOWER;
        status = finish(out, CL_EMPTY, "row_above_or_at_excluded_domain_endpoint");
        goto done;
    }

    int modulus_status = check_modulus(n, m, out);
    if (modulus_status == 1) {
        direction_from_factor(row, out);
        status = finish(out, CL_FACTOR, "proper_modulus_gcd");
        goto done;
    }
    if (modulus_status == -1) {
        status = finish(out, CL_INVALID, "modulus_gcd_equals_input");
        goto done;
    }
    mpz_sub_ui(left_high, row, 1);
    mpz_add_ui(right_low, row, 1);
    mpz_sub(left_size, left_high, low);
    mpz_add_ui(left_size, left_size, 1);
    mpz_sub(right_size, high, right_low);
    mpz_add_ui(right_size, right_size, 1);
    if (mpz_sgn(left_size) == 0) {
        out->direction = CL_HIGHER;
        status = finish(out, CL_EMPTY, "empty_left_side_after_row_check");
        goto done;
    }
    int searched_left = mpz_cmp(left_size, right_size) <= 0;
    if (searched_left)
        status = search_checked(n, low, left_high, m, w, budget, out);
    else
        status = search_checked(n, right_low, high, m, w, budget, out);
    if (status == CL_FACTOR) direction_from_factor(row, out);
    else if (status == CL_EMPTY) out->direction = searched_left ? CL_HIGHER : CL_LOWER;
done:
    mpz_clears(low, high, left_high, right_low, left_size, right_size, quotient, rem, NULL);
    return status;
}

const char *cl_status_name(cl_status status) {
    switch (status) {
        case CL_FACTOR: return "factor";
        case CL_EMPTY: return "empty";
        case CL_LIMIT: return "limit";
        case CL_INVALID: return "invalid";
    }
    return "invalid";
}

const char *cl_direction_name(cl_direction direction) {
    switch (direction) {
        case CL_HIGHER: return "HIGHER";
        case CL_LOWER: return "LOWER";
        case CL_EQUAL: return "FOUND";
        case CL_NO_DIRECTION: return "UNKNOWN";
    }
    return "UNKNOWN";
}
