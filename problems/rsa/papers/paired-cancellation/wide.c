/* Exact offset-reflection cancellation for a quadratic over odd prime powers
   p == 3 mod 4. Input: n p k a b c E. Constant 0<=E<D=p^k.
   Requires B/A = j0 mod D, 2*j0 == E+1 mod D, A=4a, B=b^2-4ac.
   Prefix must be full periods, or full periods plus (D+1)/2 if b=0 mod D.
   C11/GMP. Returns exact count or INVALID. */
#include <stdio.h>
#include <gmp.h>
#include <stdint.h>
static int prime(uint64_t p){if(p<3||p%4!=3||p>2147483647)return 0;for(uint64_t j=3;j<=p/j;j+=2)if(p%j==0)return 0;return 1;}
static void count(mpz_t ans,const mpz_t E,const mpz_t j0,const mpz_t m){mpz_t r,t;mpz_inits(r,t,NULL);mpz_mod(r,j0,m);mpz_sub(t,E,r);mpz_fdiv_q(t,t,m);mpz_neg(r,r);mpz_fdiv_q(r,r,m);mpz_sub(ans,t,r);mpz_clears(r,t,NULL);}
int main(void){mpz_t n,a,b,c,E,D,A,B,j0,t,m,prev,next,S,pow,q,r,half,ans;mpz_inits(n,a,b,c,E,D,A,B,j0,t,m,prev,next,S,pow,q,r,half,ans,NULL);unsigned long p;unsigned k;
 while(gmp_scanf("%Zd %lu %u %Zd %Zd %Zd %Zd",n,&p,&k,a,b,c,E)==7){
  if(!prime(p)||k<1||k>4096||mpz_sgn(n)<0||mpz_sgn(E)<0||mpz_divisible_ui_p(a,p)){puts("INVALID");continue;}
  mpz_ui_pow_ui(D,p,k);if(mpz_cmp(E,D)>=0){puts("INVALID");continue;}
  mpz_mul_ui(A,a,4);mpz_mul(B,b,b);mpz_submul(B,A,c);if(!mpz_invert(t,A,D))return 2;mpz_mul(j0,B,t);mpz_mod(j0,j0,D);
  mpz_mul_ui(t,j0,2);mpz_sub(t,t,E);mpz_sub_ui(t,t,1);if(!mpz_divisible_p(t,D)){puts("INVALID");continue;}
  mpz_fdiv_qr(q,r,n,D);mpz_add_ui(half,D,1);mpz_fdiv_q_2exp(half,half,1);
  int partial=mpz_sgn(r)!=0;if(partial&&(mpz_cmp(r,half)!=0||!mpz_divisible_p(b,D))){puts("INVALID");continue;}
  mpz_set_ui(m,1);mpz_set_ui(pow,1);mpz_set(prev,E);mpz_set_ui(S,0);
  for(unsigned s=0;s<k;s++){mpz_mul_ui(m,m,p);count(next,E,j0,m);if(!(s&1)){mpz_sub(t,prev,next);mpz_addmul(S,t,pow);}else{mpz_mul_ui(pow,pow,p);}mpz_set(prev,next);}
  mpz_addmul(S,prev,pow);mpz_mul(ans,q,S);
  if(partial){mpz_mod(t,c,D);mpz_add(t,t,E);int hit=mpz_cmp(t,D)>=0;mpz_set(t,S);if(hit)mpz_add_ui(t,t,1);if(mpz_odd_p(t))return 2;mpz_fdiv_q_2exp(t,t,1);mpz_add(ans,ans,t);}
  gmp_printf("%Zd\n",ans);fflush(stdout);
 }
 mpz_clears(n,a,b,c,E,D,A,B,j0,t,m,prev,next,S,pow,q,r,half,ans,NULL);return 0;}
