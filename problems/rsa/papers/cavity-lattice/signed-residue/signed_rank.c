/* Exact prime-power rank for P(x)=c+a*x^m*(1+p*R(x)).
   Source: one complete period [0,p^k-1], restricted to x=r mod p^h.
   Output: pairs (x,y), A<=y<=B, P(x)=y mod p^k. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
static unsigned long gcdul(unsigned long a,unsigned long b){while(b){unsigned long c=a%b;a=b;b=c;}return a;}
static void ap(mpz_t z,const mpz_t A,const mpz_t B,const mpz_t r,const mpz_t M){mpz_t t;mpz_init(t);mpz_sub(z,B,r);mpz_fdiv_q(z,z,M);mpz_sub(t,A,r);mpz_sub_ui(t,t,1);mpz_fdiv_q(t,t,M);mpz_sub(z,z,t);mpz_clear(t);}
static unsigned long powmod(unsigned long a,unsigned long e,unsigned long p){unsigned long b=1;for(;e;e>>=1,a=a*a%p)if(e&1)b=b*a%p;return b;}
int main(int argc,char **argv){
 if(argc<11)return 2;
 unsigned long p=strtoul(argv[1],0,10),k=strtoul(argv[2],0,10),m=strtoul(argv[3],0,10),h=strtoul(argv[4],0,10),d=strtoul(argv[10],0,10);
 if(p<2||p>997||k<1||k>10000||m<1||m>1000000||m%p==0||h>k||d>128||argc!=(int)(12+d))return 2;
 mpz_t a,c,r,A,B,D,H,q,mod,res,z,tmp,weight,unit,x,coef;mpz_inits(a,c,r,A,B,D,H,q,mod,res,z,tmp,weight,unit,x,coef,NULL);
 mpz_set_ui(tmp,p);if(!mpz_probab_prime_p(tmp,25))return 2;
 if(mpz_set_str(r,argv[5],10)||mpz_set_str(a,argv[6],10)||mpz_set_str(c,argv[7],10)||mpz_set_str(A,argv[8],10)||mpz_set_str(B,argv[9],10)||mpz_divisible_ui_p(a,p))return 2;
 mpz_ui_pow_ui(D,p,k);mpz_ui_pow_ui(H,p,h);mpz_mod(r,r,H);
 if(mpz_cmp(A,B)>0){puts("0 0");return 0;}
 unsigned long work=0;
 if(mpz_sgn(r)){
  mpz_set(tmp,r);unsigned long t=0;while(mpz_divisible_ui_p(tmp,p)){mpz_divexact_ui(tmp,tmp,p);t++;}
  unsigned long j=h+(m-1)*t;if(j>k)j=k;
  mpz_ui_pow_ui(mod,p,j);mpz_set_ui(unit,0);
  for(long i=(long)d;i>=0;i--){if(mpz_set_str(coef,argv[11+i],10))return 2;mpz_mul(unit,unit,r);mpz_add(unit,unit,coef);mpz_mod(unit,unit,mod);}
  mpz_mul_ui(unit,unit,p);mpz_add_ui(unit,unit,1);mpz_powm_ui(res,r,m,mod);mpz_mul(res,res,unit);mpz_mul(res,res,a);mpz_add(res,res,c);mpz_mod(res,res,mod);
  ap(z,A,B,res,mod);mpz_ui_pow_ui(weight,p,j-h);mpz_mul(z,z,weight);work=1;
 }else{
  unsigned long ceil=(k+m-1)/m;unsigned long t0=h>ceil?h:ceil;
  ap(z,A,B,c,D);mpz_ui_pow_ui(weight,p,k-t0);mpz_mul(z,z,weight);work=1;
  unsigned char hit[997]={0};unsigned long g=gcdul(m,p-1);for(unsigned long u=1;u<p;u++)hit[powmod(u,m,p)]=1;
  for(unsigned long t=h;t<=((k-1)/m);t++){
   mpz_ui_pow_ui(q,p,m*t);mpz_mul_ui(mod,q,p);mpz_ui_pow_ui(weight,p,(m-1)*t);mpz_mul_ui(weight,weight,g);
   for(unsigned long u=1;u<p;u++)if(hit[u]){mpz_mul_ui(res,q,u);mpz_mul(res,res,a);mpz_add(res,res,c);ap(tmp,A,B,res,mod);mpz_addmul(z,tmp,weight);work++;}
  }
 }
 gmp_printf("%Zd %lu\n",z,work);mpz_clears(a,c,r,A,B,D,H,q,mod,res,z,tmp,weight,unit,x,coef,NULL);return 0;
}
