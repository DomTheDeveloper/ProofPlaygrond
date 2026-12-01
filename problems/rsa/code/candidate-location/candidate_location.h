#ifndef CANDIDATE_LOCATION_H
#define CANDIDATE_LOCATION_H

#include <gmp.h>
#include <stdint.h>

#define CL_MAX_MODULUS 65536U
#define CL_MAX_WEIGHT 64U
/* Two root/division counters can advance per candidate; leave headroom for
 * the comparator's input-row checks as well. Mathematical counts use mpz_t. */
#define CL_MAX_CANDIDATES (UINT64_MAX / UINT64_C(2) - UINT64_C(1))

typedef enum {
    CL_FACTOR = 0,
    CL_EMPTY = 1,
    CL_LIMIT = 2,
    CL_INVALID = 3
} cl_status;

typedef enum {
    CL_NO_DIRECTION = 0,
    CL_HIGHER = 1,
    CL_LOWER = 2,
    CL_EQUAL = 3
} cl_direction;

typedef enum {
    CL_PLAN_OK = 0,
    CL_PLAN_NO_POINTS = 1,
    CL_PLAN_INVALID = 2
} cl_plan_status;

typedef struct {
    uint64_t max_plan_steps;
    /* Values above CL_MAX_CANDIDATES are invalid, not silently truncated. */
    uint64_t max_candidates;
} cl_budget;

/* Named work counters, not unit-cost claims about arbitrary-size integers.
 * One plan step is one residue label or one (a,b) pair considered, including
 * rejected labels/pairs. Each completed weight evaluation uses O(1) GMP
 * products/divisions and one square root. Candidate work has a separate cap.
 */
typedef struct {
    uint64_t plan_steps;
    uint64_t residue_labels;
    uint64_t nonunit_labels;
    uint64_t empty_branches;
    uint64_t eligible_branches;
    uint64_t weight_pairs;
    uint64_t weight_evaluations;
    uint64_t completed_branch_plans;
    uint64_t completed_branches;
    uint64_t candidates;
    uint64_t discriminant_square_tests;
    uint64_t discriminant_square_roots;
    uint64_t root_divisibility_tests;
    uint64_t factor_divisions;
    uint64_t exact_product_checks;
    uint64_t modulus_gcds;
} cl_counts;

typedef struct {
    unsigned int a, b;
    uint32_t modulus, residue, lift_gcd;
    mpz_t first_x, last_x;
    mpz_t lower_sum, upper_sum;
    mpz_t stride, residue_sum;
    mpz_t first_sum, last_sum, candidate_count;
} cl_plan;

typedef struct {
    cl_status status;
    cl_direction direction;
    const char *reason;
    cl_counts counts;
    mpz_t factor_low, factor_high;
    mpz_t searched_low, searched_high;
    mpz_t next_sum;
    uint32_t next_residue;
    int has_plan;
    int has_next_sum;
    cl_plan plan;
} cl_result;

void cl_plan_init(cl_plan *plan);
void cl_plan_clear(cl_plan *plan);
void cl_result_init(cl_result *result);
void cl_result_clear(cl_result *result);

/* Compute the exact AP envelope and its partial-stationarity progression.
 * Assumptions are checked: N>=2, 2<=low<=high<N, 1<=m<=CL_MAX_MODULUS,
 * gcd(N,m)=gcd(r,m)=1, 0<=r<m, and 1<=a,b<=CL_MAX_WEIGHT.
 * m=1,r=0 is the unconstrained branch. Nonprimitive weights are allowed by
 * this single-weight API; the optimizer below considers primitive pairs only.
 */
cl_plan_status cl_plan_weight(const mpz_t n, const mpz_t low, const mpz_t high,
                             uint32_t m, uint32_t r,
                             unsigned int a, unsigned int b, cl_plan *plan);

/* Cover every public unit residue branch in an inclusive divisor interval.
 * A proper gcd(N,m) is returned immediately, even outside the interval.
 * Otherwise EMPTY means every branch was planned and all its candidate sums
 * decoded without a divisor. LIMIT never certifies an uncompleted interval.
 */
cl_status cl_search_window(const mpz_t n, const mpz_t low, const mpz_t high,
                           uint32_t m, unsigned int weight_limit,
                           const cl_budget *budget, cl_result *result);

/* Exact comparison under the explicit promise that N is an odd product of
 * two distinct primes p>q. This routine does not certify that promise.
 * It searches the shorter numerical side of [isqrt(N)+1, floor(N/3)].
 * A factor result carries its comparison to R; EMPTY can also carry a proved
 * HIGHER/LOWER direction. LIMIT carries no direction.
 */
cl_status cl_hilo(const mpz_t n, const mpz_t row, uint32_t m,
                  unsigned int weight_limit, const cl_budget *budget,
                  cl_result *result);

const char *cl_status_name(cl_status status);
const char *cl_direction_name(cl_direction direction);

#endif
