/* Exact paired quadratic floor sums; known odd prime-power denominator.
   Input: n p k a b c e0 step emax mode (mode=0 compressed,1 direct).
   E(x)=min(emax,e0+floor(x/step)), 0<=e0<=emax<D.
   p <= 2^31-1, k<=4096; certified by trial division of machine-word p.
   GMP, C11. Every line returns exact count or INVALID. */
#include <gmp.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <limits.h>
static uint64_t mul(uint64_t a,uint64_t b,uint64_t p){return a*b%p;}
static uint64_t power(uint64_t a,uint64_t e,uint64_t p){uint64_t r=1;while(e){if(e&1)r=mul(r,a,p);a=mul(a,a,p);e>>=1;}return r;}
static int prime(uint64_t p){if(p<3||!(p&1)||p>2147483647)return 0;for(uint64_t j=3;j<=p/j;j+=2)if(p%j==0)return 0;return 1;}
/* Tonelli-Shanks, returns one root, or -1. */
static int64_t rootp(uint64_t a,uint64_t p,uint64_t z){if(!a)return 0;if(power(a,(p-1)/2,p)!=1)return -1;if(p%4==3)return (int64_t)power(a,(p+1)/4,p);uint64_t q=p-1;unsigned s=0;while(!(q&1)){q>>=1;s++;}uint64_t c=power(z,q,p),t=power(a,q,p),r=power(a,(q+1)/2,p);unsigned m=s;while(t!=1){unsigned i=0;uint64_t y=t;while(y!=1&&i<m){y=mul(y,y,p);i++;}if(i==m)abort();uint64_t b=c;for(unsigned j=0;j<m-i-1;j++)b=mul(b,b,p);r=mul(r,b,p);c=mul(b,b,p);t=mul(t,c,p);m=i;}return (int64_t)r;}
/* Add count of x in [lo,n) with x = root modulo modulus. */
static void add_coset(mpz_t ans,const mpz_t lo,const mpz_t n,const mpz_t root,const mpz_t mod){mpz_t a,b;mpz_inits(a,b,NULL);mpz_sub(a,n,root);mpz_sub_ui(a,a,1);mpz_fdiv_q(a,a,mod);mpz_sub(b,lo,root);mpz_sub_ui(b,b,1);mpz_fdiv_q(b,b,mod);mpz_sub(a,a,b);mpz_add(ans,ans,a);mpz_clears(a,b,NULL);}
static void quadratic(mpz_t ans,const mpz_t delta,const mpz_t b,const mpz_t inv,const mpz_t D,unsigned long p,unsigned k,uint64_t z,const mpz_t lo,const mpz_t n){
 mpz_t d,u,r,m,t,s,h,w,x;mpz_inits(d,u,r,m,t,s,h,w,x,NULL);mpz_mod(d,delta,D);
 if(mpz_sgn(d)==0){mpz_ui_pow_ui(m,p,(k+1)/2);mpz_neg(x,b);mpz_mul(x,x,inv);mpz_mod(x,x,m);add_coset(ans,lo,n,x,m);goto done;}
 mpz_set(u,d);unsigned v=0;while(mpz_divisible_ui_p(u,p)){mpz_divexact_ui(u,u,p);v++;}if(v&1)goto done;
 unsigned half=v/2, e=k-v;int64_t rt=rootp(mpz_fdiv_ui(u,p),p,z);if(rt<0)goto done;
 mpz_set_ui(r,(unsigned long)rt);unsigned j=1;
 while(j<e){unsigned ne=j>e-j?e:2*j;mpz_ui_pow_ui(m,p,ne);mpz_mul_ui(t,r,2);if(!mpz_invert(s,t,m))abort();mpz_mul(t,r,r);mpz_sub(t,t,u);mpz_mul(t,t,s);mpz_sub(r,r,t);mpz_mod(r,r,m);j=ne;}
 mpz_ui_pow_ui(h,p,half);mpz_mul(r,r,h);mpz_ui_pow_ui(m,p,k-half);
 mpz_sub(x,r,b);mpz_mul(x,x,inv);mpz_mod(x,x,m);add_coset(ans,lo,n,x,m);
 mpz_neg(w,r);mpz_sub(x,w,b);mpz_mul(x,x,inv);mpz_mod(x,x,m);add_coset(ans,lo,n,x,m);
 done:mpz_clears(d,u,r,m,t,s,h,w,x,NULL);
}
int main(void){
 mpz_t n,a,b,c,step,D,inv,delta,lo,ans,x,t,r,E,q;mpz_inits(n,a,b,c,step,D,inv,delta,lo,ans,x,t,r,E,q,NULL);
 unsigned long p,e0,emax;unsigned k,mode;while(gmp_scanf("%Zd %lu %u %Zd %Zd %Zd %lu %Zd %lu %u",n,&p,&k,a,b,c,&e0,step,&emax,&mode)==10){
 if(!prime(p)||k<1||k>4096||mpz_sgn(n)<0||mpz_sgn(step)<=0||e0>emax||emax>1000000||mpz_divisible_ui_p(a,p)||mode>1){puts("INVALID");continue;}
 mpz_ui_pow_ui(D,p,k);if(mpz_cmp_ui(D,emax)<=0){puts("INVALID");continue;}
 mpz_set_ui(ans,0);
 if(mode==0){uint64_t z=2;while(power(z,(p-1)/2,p)!=p-1)z++;
  mpz_mul_ui(t,a,2);if(!mpz_invert(inv,t,D))abort();
  for(unsigned long j=1;j<=emax;j++){if(j<=e0)mpz_set_ui(lo,0);else mpz_mul_ui(lo,step,j-e0);if(mpz_cmp(lo,n)>=0)break;
   mpz_add_ui(t,c,j);mpz_mul(t,t,a);mpz_mul_ui(t,t,4);mpz_mul(delta,b,b);mpz_sub(delta,delta,t);quadratic(ans,delta,b,inv,D,p,k,z,lo,n);}
 }else{if(mpz_cmp_ui(n,100000000)>0){puts("INVALID");continue;}
  for(mpz_set_ui(x,0);mpz_cmp(x,n)<0;mpz_add_ui(x,x,1)){mpz_fdiv_q(E,x,step);mpz_add_ui(E,E,e0);if(mpz_cmp_ui(E,emax)>0)mpz_set_ui(E,emax);mpz_mul(t,a,x);mpz_add(t,t,b);mpz_mul(t,t,x);mpz_add(t,t,c);mpz_mod(r,t,D);mpz_add(r,r,E);if(mpz_cmp(r,D)>=0)mpz_add_ui(ans,ans,1);}}
 gmp_printf("%Zd\n",ans);fflush(stdout);
 }
 mpz_clears(n,a,b,c,step,D,inv,delta,lo,ans,x,t,r,E,q,NULL);return 0;
}
