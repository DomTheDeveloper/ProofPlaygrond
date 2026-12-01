/* Exact tangent/chord lattice counts; GMP, C11. Input lines: N L U V m lift (L <= V <= U; V=U for full strip).
   m <= 1000000; lift=1 or 2. m=1 means unrestricted. gcd(N,m)=1. */
#include <gmp.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

static void floors(mpz_t out, const mpz_t nn, const mpz_t mm,
                   const mpz_t aa, const mpz_t bb) {
    mpz_t n,m,a,b,q,t,v; mpz_inits(n,m,a,b,q,t,v,NULL);
    mpz_set(n,nn); mpz_set(m,mm); mpz_set(a,aa); mpz_set(b,bb); mpz_set_ui(out,0);
    for (;;) {
        mpz_fdiv_qr(q,a,a,m);
        mpz_sub_ui(t,n,1); mpz_mul(t,t,n); mpz_divexact_ui(t,t,2);
        mpz_addmul(out,q,t);
        mpz_fdiv_qr(q,b,b,m); mpz_addmul(out,q,n);
        mpz_mul(v,a,n); mpz_add(v,v,b);
        if(mpz_cmp(v,m)<0) break;
        mpz_fdiv_qr(n,b,v,m); mpz_swap(a,m);
    }
    mpz_clears(n,m,a,b,q,t,v,NULL);
}
static void line_sum(mpz_t out,const mpz_t n,const mpz_t alpha,const mpz_t beta,
 const mpz_t A,const mpz_t x0,unsigned long step,unsigned long y0,
 unsigned long y1,unsigned long period,int sign) {
    mpz_t den,a,b,t; mpz_inits(den,a,b,t,NULL);
    mpz_mul_ui(den,beta,period);
    mpz_mul_ui(a,alpha,step); mpz_neg(a,a); mpz_submul_ui(a,beta,y1);
    mpz_sub(t,A,x0); mpz_mul(b,alpha,t); mpz_submul_ui(b,beta,y0);
    if(sign<0){mpz_neg(a,a);mpz_neg(b,b);}
    floors(out,n,den,a,b); mpz_clears(den,a,b,t,NULL);
}
static unsigned long invmod(unsigned long r,unsigned long m){
    if(m==1) return 0;
    mpz_t a,b; mpz_inits(a,b,NULL); mpz_set_ui(a,r);mpz_set_ui(b,m);
    unsigned long v=mpz_invert(a,a,b)?mpz_get_ui(a):m;
    mpz_clears(a,b,NULL);return v;
}
static int count(mpz_t out,const mpz_t N,const mpz_t L,const mpz_t U,const mpz_t V,
                 unsigned long m,int lift){
    if(m<1 || m>1000000 || (lift!=1 && lift!=2) || mpz_cmp_ui(N,2)<0 ||
       mpz_cmp_ui(L,2)<0 || mpz_cmp(V,L)<0 || mpz_cmp(U,V)<0 || mpz_cmp(U,N)>=0 || mpz_gcd_ui(NULL,N,m)!=1) return 0;
    mpz_t A,B,D,fourN,x0,n,t,s1,s2;mpz_inits(A,B,D,fourN,x0,n,t,s1,s2,NULL);
    mpz_add(A,L,U);mpz_mul(B,L,U);mpz_mul(D,A,A);mpz_mul_ui(fourN,N,4);
    mpz_set_ui(out,0);
    for(unsigned long r=0;r<m;r++){
        unsigned long inv=invmod(r,m);if(inv==m)continue;
        unsigned long s=(unsigned long)((uint64_t)mpz_fdiv_ui(N,m)*inv%m);
        unsigned long off=(r+m-mpz_fdiv_ui(L,m))%m;
        mpz_add_ui(x0,L,off);if(mpz_cmp(x0,V)>0)continue;
        mpz_sub(n,V,x0);mpz_fdiv_q_ui(n,n,m);mpz_add_ui(n,n,1);
        unsigned long y0=s,y1=0,period=m;
        if(lift==2){
            mpz_mul_ui(t,x0,s);mpz_sub(t,N,t);mpz_divexact_ui(t,t,m);
            unsigned long c=(unsigned long)((uint64_t)mpz_fdiv_ui(t,m)*inv%m);
            unsigned long d=(m-(unsigned long)((uint64_t)s*inv%m))%m;
            y0=s+m*c;y1=m*d;period=m*m;
        }
        line_sum(s1,n,N,B,A,x0,m,y0,y1,period,+1);
        line_sum(s2,n,fourN,D,A,x0,m,y0,y1,period,-1);
        mpz_add(out,out,s1);mpz_add(out,out,s2);mpz_add(out,out,n);
    }
    mpz_clears(A,B,D,fourN,x0,n,t,s1,s2,NULL);return 1;
}
int main(void){
    mpz_t N,L,U,V,C;mpz_inits(N,L,U,V,C,NULL);unsigned long m;int lift;
    while(gmp_scanf("%Zd %Zd %Zd %Zd %lu %d",N,L,U,V,&m,&lift)==6){
        if(count(C,N,L,U,V,m,lift))gmp_printf("%Zd\n",C);else puts("INVALID");
    }
    mpz_clears(N,L,U,V,C,NULL);return 0;
}
