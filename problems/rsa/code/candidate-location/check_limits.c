/* Independent exhaustion checks against brute arithmetic oracles.
 * This is a bounded correctness suite; it records no timing measurements.
 */
#include "candidate_location.h"
#include <stdio.h>
#include <stdlib.h>

static unsigned long cases = 0;
#define REQUIRE(c) do { if (!(c)) { fprintf(stderr, "audit failure line %d, case %lu\n", __LINE__, cases); exit(1); } } while (0)
static unsigned int gcd_ref(unsigned int a, unsigned int b) {
    while (b) { unsigned int t = a % b; a = b; b = t; }
    return a;
}
static void counters(const cl_result *r, const cl_budget *budget) {
    REQUIRE(r->counts.plan_steps <= budget->max_plan_steps);
    REQUIRE(r->counts.candidates <= budget->max_candidates);
    REQUIRE(r->counts.plan_steps == r->counts.residue_labels + r->counts.weight_pairs);
    REQUIRE(r->counts.candidates == r->counts.discriminant_square_tests);
    REQUIRE(r->counts.discriminant_square_roots <= r->counts.candidates);
    REQUIRE(r->counts.root_divisibility_tests <= 2*r->counts.discriminant_square_roots);
    REQUIRE(r->counts.completed_branches <= r->counts.eligible_branches);
    if (r->status == CL_LIMIT) REQUIRE(r->direction == CL_NO_DIRECTION);
}
static void product(const cl_result *r, const mpz_t n, mpz_t temp) {
    REQUIRE(mpz_cmp_ui(r->factor_low, 1) > 0);
    REQUIRE(mpz_cmp(r->factor_low, r->factor_high) <= 0);
    mpz_mul(temp, r->factor_low, r->factor_high);
    REQUIRE(mpz_cmp(temp, n) == 0);
}
int main(void) {
    const unsigned int moduli[] = {1, 4, 7, 12};
    const unsigned int caps[] = {0, 1, 2, 3, 5, 9};
    const unsigned int primes[] = {3, 5, 7, 11, 13, 17, 19, 23};
    mpz_t n, lo, hi, row, temp;
    mpz_inits(n, lo, hi, row, temp, NULL);
    cl_result r; cl_result_init(&r);
    for (unsigned int nv=17; nv<=97; nv+=4) {
        mpz_set_ui(n,nv);
        for (unsigned int kind=0; kind<5; ++kind) {
            unsigned int lv = kind==0 ? 2 : kind==1 ? nv/3 : kind==2 ? nv/2 : kind==3 ? nv-3 : 3;
            unsigned int hv = kind==0 ? nv-1 : kind==1 ? lv+3 : kind==2 ? lv : kind==3 ? nv-1 : 8;
            mpz_set_ui(lo,lv); mpz_set_ui(hi,hv);
            int has=0; for (unsigned int d=lv;d<=hv;++d) if(nv%d==0) has=1;
            for (unsigned int mi=0;mi<4;++mi) for(unsigned int w=1;w<=2;++w)
                for(unsigned int ci=0;ci<6;++ci) for(unsigned int k=0;k<=2;++k) {
                    cl_budget budget={caps[ci],k}; ++cases;
                    cl_status st=cl_search_window(n,lo,hi,moduli[mi],w,&budget,&r);
                    REQUIRE(st==CL_FACTOR || st==CL_EMPTY || st==CL_LIMIT);
                    counters(&r,&budget);
                    if(st==CL_EMPTY) REQUIRE(!has);
                    if(st==CL_FACTOR) {
                        product(&r,n,temp);
                        if(gcd_ref(nv,moduli[mi])==1) {
                            unsigned long f=mpz_get_ui(r.factor_low), g=mpz_get_ui(r.factor_high);
                            REQUIRE((lv<=f && f<=hv) || (lv<=g && g<=hv));
                        }
                    }
                }
        }
    }
    unsigned long windows=cases;
    for(unsigned int pi=0;pi<8;++pi) for(unsigned int qi=pi+1;qi<8;++qi) {
        unsigned int nv=primes[pi]*primes[qi]; mpz_set_ui(n,nv);
        unsigned int cuts[]={0,1,2,primes[pi],primes[qi]-1,primes[qi],primes[qi]+1,nv/3,nv/3+1,nv};
        for(unsigned int ri=0;ri<10;++ri) {
            mpz_set_ui(row,cuts[ri]);
            cl_direction expected=primes[qi]>cuts[ri]?CL_HIGHER:primes[qi]<cuts[ri]?CL_LOWER:CL_EQUAL;
            for(unsigned int mi=0;mi<4;++mi) for(unsigned int ci=0;ci<6;++ci) for(unsigned int k=0;k<=2;++k) {
                cl_budget budget={caps[ci],k}; ++cases;
                cl_status st=cl_hilo(n,row,moduli[mi],2,&budget,&r);
                REQUIRE(st==CL_FACTOR || st==CL_EMPTY || st==CL_LIMIT);
                counters(&r,&budget);
                if(st==CL_LIMIT) REQUIRE(r.direction==CL_NO_DIRECTION);
                else REQUIRE(r.direction==expected);
                if(st==CL_FACTOR) product(&r,n,temp);
            }
        }
    }
    printf("{\"schema\":\"rsa-candidate-location-limit-check-v1\",\"status\":\"ok\",\"truncated_window_cases\":%lu,\"truncated_hilo_cases\":%lu}\n",windows,cases-windows);
    cl_result_clear(&r); mpz_clears(n,lo,hi,row,temp,NULL);
    return 0;
}
