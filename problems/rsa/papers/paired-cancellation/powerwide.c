/* Exact complete/half-period cancellation for P(x)=a*x^m+c.
   n p k m a c E. p=3 mod 4 prime, gcd(m,p-1)=2, p does not divide m,
   2*(-c)=E+1 mod p^k. Constant 0<=E<p^k. GMP/C11. */
#include <stdio.h>
#include <gmp.h>
#include <stdint.h>
static int prime(uint64_t p){if(p<3||p%4!=3||p>2147483647)return 0;for(uint64_t j=3;j<=p/j;j+=2)if(p%j==0)return 0;return 1;}
static unsigned long gcd(unsigned long a,unsigned long b){while(b){unsigned long t=a%b;a=b;b=t;}return a;}
static void count(mpz_t ans,const mpz_t E,const mpz_t j0,const mpz_t mod){mpz_t r,t;mpz_inits(r,t,NULL);mpz_mod(r,j0,mod);mpz_sub(t,E,r);mpz_fdiv_q(t,t,mod);mpz_neg(r,r);mpz_fdiv_q(r,r,mod);mpz_sub(ans,t,r);mpz_clears(r,t,NULL);}
int main(void){mpz_t n,a,c,E,D,j0,t,mod,prev,next,S,pow,q,r,half,ans;mpz_inits(n,a,c,E,D,j0,t,mod,prev,next,S,pow,q,r,half,ans,NULL);unsigned long p;unsigned k,m;
 while(gmp_scanf("%Zd %lu %u %u %Zd %Zd %Zd",n,&p,&k,&m,a,c,E)==7){
  if(!prime(p)||k<1||k>4096||m<2||m>4096||gcd(m,p-1)!=2||m%p==0||mpz_sgn(n)<0||mpz_sgn(E)<0||mpz_divisible_ui_p(a,p)){puts("INVALID");continue;}
  mpz_ui_pow_ui(D,p,k);if(mpz_cmp(E,D)>=0){puts("INVALID");continue;}
  mpz_neg(j0,c);mpz_mod(j0,j0,D);mpz_mul_ui(t,j0,2);mpz_sub(t,t,E);mpz_sub_ui(t,t,1);if(!mpz_divisible_p(t,D)){puts("INVALID");continue;}
  mpz_fdiv_qr(q,r,n,D);mpz_add_ui(half,D,1);mpz_fdiv_q_2exp(half,half,1);int partial=mpz_sgn(r)!=0;if(partial&&mpz_cmp(r,half)!=0){puts("INVALID");continue;}
  mpz_set_ui(mod,1);mpz_set(prev,E);mpz_set_ui(S,0);
  for(unsigned s=0;s<k;s++){mpz_mul_ui(mod,mod,p);count(next,E,j0,mod);if(s%m==0){mpz_ui_pow_ui(pow,p,(m-1)*(s/m));mpz_sub(t,prev,next);mpz_addmul(S,t,pow);}mpz_set(prev,next);}
  mpz_ui_pow_ui(pow,p,k-(k+m-1)/m);mpz_addmul(S,prev,pow);mpz_mul(ans,q,S);
  if(partial){mpz_mod(t,c,D);mpz_add(t,t,E);int hit=mpz_cmp(t,D)>=0;mpz_set(t,S);if(hit)mpz_add_ui(t,t,1);if(mpz_odd_p(t))return 2;mpz_fdiv_q_2exp(t,t,1);mpz_add(ans,ans,t);}
  gmp_printf("%Zd\n",ans);fflush(stdout);
 }
 mpz_clears(n,a,c,E,D,j0,t,mod,prev,next,S,pow,q,r,half,ans,NULL);return 0;}
