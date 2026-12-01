#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
int main(void){
    gmp_randstate_t rng;gmp_randinit_mt(rng);gmp_randseed_ui(rng,20261201);
    mpz_t p,q;mpz_inits(p,q,NULL);
    for(int b=256;b<=1024;b*=2){
        for(int k=0;k<20;k++){
            do{mpz_urandomb(p,rng,b);mpz_setbit(p,b-1);mpz_nextprime(p,p);}while(mpz_sizeinbase(p,2)!=b);
            do{mpz_urandomb(q,rng,b);mpz_setbit(q,b-1);mpz_nextprime(q,q);}while(mpz_sizeinbase(q,2)!=b || mpz_cmp(p,q)==0);
            gmp_printf("%d %Zd %Zd\n",2*b,p,q);
        }
    }
    mpz_clears(p,q,NULL);gmp_randclear(rng);return 0;
}
