#include "candidate_location.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void usage(FILE *stream, const char *program) {
    fprintf(stream,
        "usage:\n"
        "  %s window N L U [options]\n"
        "  %s hilo N R [options]\n"
        "  %s plan N L U M RESIDUE A B\n"
        "options: --modulus M --weights W --plan-steps P --candidates K\n"
        "defaults: M=60 W=8 P=100000 K=10000\n"
        "maximum K for safe operation counters: %" PRIu64 "\n"
        "hilo requires the promise N=p*q for distinct odd primes p>q.\n"
        "All endpoints are inclusive. Large integers are printed as strings.\n",
        program, program, program, (uint64_t)CL_MAX_CANDIDATES);
}

static int parse_u64(const char *text, uint64_t *value) {
    if (text == NULL || *text == '\0' || *text == '-' || *text == '+') return 0;
    for (const char *p = text; *p; ++p)
        if (*p < '0' || *p > '9') return 0;
    errno = 0;
    char *end = NULL;
    unsigned long long parsed = strtoull(text, &end, 10);
    if (errno == ERANGE || end == text || *end != '\0' || parsed > UINT64_MAX)
        return 0;
    *value = (uint64_t)parsed;
    return 1;
}

static int parse_integer(mpz_t result, const char *text) {
    if (text == NULL || *text == '\0') return 0;
    const char *p = text;
    if (*p == '-' || *p == '+') ++p;
    if (*p == '\0') return 0;
    for (; *p; ++p) if (*p < '0' || *p > '9') return 0;
    return mpz_set_str(result, text, 10) == 0;
}

static void print_plan(const cl_plan *p) {
    printf("{\"a\":%u,\"b\":%u,\"modulus\":%" PRIu32
           ",\"residue\":%" PRIu32 ",\"lift_gcd\":%" PRIu32,
           p->a, p->b, p->modulus, p->residue, p->lift_gcd);
    gmp_printf(",\"x_interval\":[\"%Zd\",\"%Zd\"]"
               ",\"sum_interval\":[\"%Zd\",\"%Zd\"]"
               ",\"stride\":\"%Zd\",\"sum_residue\":\"%Zd\""
               ",\"first_sum\":\"%Zd\",\"last_sum\":\"%Zd\""
               ",\"candidate_count\":\"%Zd\"}",
               p->first_x, p->last_x, p->lower_sum, p->upper_sum,
               p->stride, p->residue_sum, p->first_sum, p->last_sum,
               p->candidate_count);
}

static void print_counts(const cl_counts *c) {
    printf("{\"plan_steps\":%" PRIu64
           ",\"residue_labels\":%" PRIu64
           ",\"nonunit_labels\":%" PRIu64
           ",\"empty_branches\":%" PRIu64
           ",\"eligible_branches\":%" PRIu64
           ",\"weight_pairs\":%" PRIu64
           ",\"weight_evaluations\":%" PRIu64
           ",\"completed_branch_plans\":%" PRIu64
           ",\"completed_branches\":%" PRIu64
           ",\"candidates\":%" PRIu64
           ",\"discriminant_square_tests\":%" PRIu64
           ",\"discriminant_square_roots\":%" PRIu64
           ",\"root_divisibility_tests\":%" PRIu64
           ",\"factor_divisions\":%" PRIu64
           ",\"exact_product_checks\":%" PRIu64
           ",\"modulus_gcds\":%" PRIu64 "}",
           c->plan_steps, c->residue_labels, c->nonunit_labels,
           c->empty_branches, c->eligible_branches, c->weight_pairs,
           c->weight_evaluations, c->completed_branch_plans,
           c->completed_branches, c->candidates, c->discriminant_square_tests,
           c->discriminant_square_roots, c->root_divisibility_tests,
           c->factor_divisions, c->exact_product_checks, c->modulus_gcds);
}

static void print_result(const mpz_t n, const cl_budget *budget,
                           const cl_result *result, int hilo) {
    gmp_printf("{\"N\":\"%Zd\",\"status\":\"%s\",\"reason\":\"%s\"",
               n, cl_status_name(result->status), result->reason);
    if (hilo) printf(",\"direction\":\"%s\",\"semiprime_promise\":true",
                     cl_direction_name(result->direction));
    printf(",\"factors\":");
    if (result->status == CL_FACTOR)
        gmp_printf("[\"%Zd\",\"%Zd\"]", result->factor_low, result->factor_high);
    else printf("null");
    printf(",\"searched_interval\":");
    if (mpz_sgn(result->searched_low) > 0)
        gmp_printf("[\"%Zd\",\"%Zd\"]", result->searched_low, result->searched_high);
    else printf("null");
    printf(",\"budget\":{\"plan_steps\":%" PRIu64
           ",\"candidates\":%" PRIu64 "},\"counts\":",
           budget->max_plan_steps, budget->max_candidates);
    print_counts(&result->counts);
    printf(",\"last_complete_plan\":");
    if (result->has_plan) print_plan(&result->plan);
    else printf("null");
    printf(",\"next_residue\":%" PRIu32 ",\"next_sum\":", result->next_residue);
    if (result->has_next_sum) gmp_printf("\"%Zd\"", result->next_sum);
    else printf("null");
    printf("}\n");
}

int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) {
        usage(stdout, argv[0]);
        return 0;
    }
    if (argc < 2) { usage(stderr, argv[0]); return 2; }
    int is_window = !strcmp(argv[1], "window");
    int is_hilo = !strcmp(argv[1], "hilo");
    int is_plan = !strcmp(argv[1], "plan");
    int required = is_plan ? 9 : is_window ? 5 : is_hilo ? 4 : 0;
    if (required == 0 || argc < required) { usage(stderr, argv[0]); return 2; }
    mpz_t n, low, high;
    mpz_inits(n, low, high, NULL);
    int valid = parse_integer(n, argv[2]) && parse_integer(low, argv[3]);
    if (!is_hilo) valid = valid && parse_integer(high, argv[4]);
    if (!valid) {
        fprintf(stderr, "error: expected signed decimal integer arguments\n");
        mpz_clears(n, low, high, NULL);
        return 2;
    }
    if (is_plan) {
        uint64_t m, r, a, b;
        valid = argc == 9 && parse_u64(argv[5], &m) && parse_u64(argv[6], &r) &&
                parse_u64(argv[7], &a) && parse_u64(argv[8], &b) &&
                m <= CL_MAX_MODULUS && r <= UINT32_MAX &&
                a <= CL_MAX_WEIGHT && b <= CL_MAX_WEIGHT;
        if (!valid) {
            fprintf(stderr, "error: invalid plan parameters\n");
            mpz_clears(n, low, high, NULL);
            return 2;
        }
        cl_plan plan;
        cl_plan_init(&plan);
        cl_plan_status status = cl_plan_weight(n, low, high, (uint32_t)m,
                                               (uint32_t)r, (unsigned int)a,
                                               (unsigned int)b, &plan);
        printf("{\"status\":\"%s\",\"plan\":",
               status == CL_PLAN_OK ? "plan" :
               status == CL_PLAN_NO_POINTS ? "no_points" : "invalid");
        if (status == CL_PLAN_OK) print_plan(&plan);
        else printf("null");
        printf("}\n");
        cl_plan_clear(&plan);
        mpz_clears(n, low, high, NULL);
        return status == CL_PLAN_INVALID ? 2 : 0;
    }
    uint32_t modulus = 60;
    unsigned int weights = 8;
    cl_budget budget = {100000, 10000};
    int candidate_cap_error = 0;
    for (int i = required; i < argc; i += 2) {
        uint64_t value;
        if (i + 1 >= argc || !parse_u64(argv[i+1], &value)) {
            valid = 0;
            break;
        }
        if (!strcmp(argv[i], "--modulus") && value >= 1 && value <= CL_MAX_MODULUS)
            modulus = (uint32_t)value;
        else if (!strcmp(argv[i], "--weights") && value >= 1 && value <= CL_MAX_WEIGHT)
            weights = (unsigned int)value;
        else if (!strcmp(argv[i], "--plan-steps")) budget.max_plan_steps = value;
        else if (!strcmp(argv[i], "--candidates")) {
            if (value > CL_MAX_CANDIDATES) {
                candidate_cap_error = 1;
                valid = 0;
                break;
            }
            budget.max_candidates = value;
        }
        else { valid = 0; break; }
    }
    if (!valid) {
        if (candidate_cap_error)
            fprintf(stderr, "error: --candidates exceeds safe counter limit %" PRIu64 "\n",
                    (uint64_t)CL_MAX_CANDIDATES);
        else
            fprintf(stderr, "error: invalid option or operation limit\n");
        mpz_clears(n, low, high, NULL);
        return 2;
    }
    cl_result result;
    cl_result_init(&result);
    cl_status status = is_hilo ? cl_hilo(n, low, modulus, weights, &budget, &result) :
                     cl_search_window(n, low, high, modulus, weights, &budget, &result);
    print_result(n, &budget, &result, is_hilo);
    cl_result_clear(&result);
    mpz_clears(n, low, high, NULL);
    return status == CL_INVALID ? 2 : status == CL_LIMIT ? 1 : 0;
}
