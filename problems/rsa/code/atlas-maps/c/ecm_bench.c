/* ECM throughput probe: run a fixed number of curves at B1/B2 on a hard composite
 * (factors too large to be found, so every curve runs) and print curves/second.
 * usage: ecm_bench N B1 B2 CURVES */
#define _POSIX_C_SOURCE 199309L
#include "factor.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static double now_sec(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }

int main(int argc,char**argv){
    if(argc<5){fprintf(stderr,"usage: %s N B1 B2 CURVES\n",argv[0]);return 2;}
    mpz_t N,out; mpz_init(out); mpz_init_set_str(N,argv[1],10);
    unsigned long b1=strtoul(argv[2],0,10),b2=strtoul(argv[3],0,10); int curves=atoi(argv[4]);
    gmp_randstate_t rs; gmp_randinit_default(rs); gmp_randseed_ui(rs,1);
    double t=now_sec();
    int found=fe_ecm(N,b1,b2,curves,rs,0,out);
    double dt=now_sec()-t;
    printf("C   curves=%d B1=%lu B2=%lu  %.3fs  %.1f curves/s  found=%d\n",
           curves,b1,b2,dt,curves/dt,found);
    mpz_clears(N,out,NULL); gmp_randclear(rs); return 0;
}
