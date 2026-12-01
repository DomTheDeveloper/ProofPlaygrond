/* Bounded public RSA-280 probes: p-1 stage 1/2 and weighted Fermat cavity tips.
   Standard algorithms, not new general factoring bounds. GMP/C11. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <stdint.h>
static const char *target="1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789";
static double sec(clock_t t){return (double)(clock()-t)/CLOCKS_PER_SEC;}
static unsigned gcd(unsigned a,unsigned b){while(b){unsigned t=a%b;a=b;b=t;}return a;}
static int verify(const mpz_t f,const mpz_t N){if(mpz_cmp_ui(f,1)<=0||mpz_cmp(f,N)>=0||!mpz_divisible_p(N,f))return 0;mpz_t q,p;mpz_inits(q,p,NULL);mpz_divexact(q,N,f);mpz_mul(p,f,q);if(mpz_cmp(p,N)){abort();}gmp_printf("FOUND p=%Zd q=%Zd\n",f,q);mpz_clears(q,p,NULL);return 1;}
static int pm1(const mpz_t N,unsigned B1,unsigned B2){
 unsigned char *composite=calloc((size_t)B2+1,1);if(!composite)abort();for(unsigned p=2;p<=B2/p;p++)if(!composite[p])for(unsigned j=p*p;j<=B2;j+=p)composite[j]=1;
 mpz_t a,g,t,z,prod,block[128];mpz_inits(a,g,t,z,prod,NULL);for(int i=0;i<128;i++)mpz_init(block[i]);int found=0;
 for(unsigned base=2;base<=3&&!found;base++){
  clock_t st=clock();mpz_set_ui(a,base);unsigned long n1=0,n2=0;for(unsigned p=2;p<=B1;p++)if(!composite[p]){unsigned power=p;while(power<=B1/p)power*=p;mpz_powm_ui(a,a,power,N);n1++;}
  mpz_sub_ui(t,a,1);mpz_gcd(g,t,N);if(verify(g,N)){found=1;break;}if(mpz_cmp(g,N)==0){printf("p-1 base=%u stage1 gcd=N; no split\n",base);continue;}
  mpz_set_ui(prod,1);unsigned k=0;for(unsigned p=B1+1;p<=B2;p++)if(!composite[p]){mpz_powm_ui(z,a,p,N);mpz_sub_ui(block[k],z,1);mpz_mul(prod,prod,block[k]);mpz_mod(prod,prod,N);n2++;k++;
    if(k==128){mpz_gcd(g,prod,N);if(verify(g,N)){found=1;break;}if(mpz_cmp(g,N)==0)for(unsigned i=0;i<k;i++){mpz_gcd(g,block[i],N);if(verify(g,N)){found=1;break;}}if(found)break;k=0;mpz_set_ui(prod,1);}}
  if(!found&&k){mpz_gcd(g,prod,N);if(verify(g,N))found=1;else if(mpz_cmp(g,N)==0)for(unsigned i=0;i<k;i++){mpz_gcd(g,block[i],N);if(verify(g,N)){found=1;break;}}}
  printf("p-1 base=%u B1=%u B2=%u stage1_primes=%lu stage2_primes=%lu cpu_seconds=%.6f found=%d\n",base,B1,B2,n1,n2,sec(st),found);fflush(stdout);
 }
 for(int i=0;i<128;i++){mpz_clear(block[i]);}mpz_clears(a,g,t,z,prod,NULL);free(composite);return found;
}
static int weighted(const mpz_t N,unsigned W,unsigned steps){
 mpz_t K,C,D,z,x,den;mpz_inits(K,C,D,z,x,den,NULL);uint64_t rows=0,tests=0,squares=0;clock_t st=clock();int found=0;
 for(unsigned b=1;b<=W&&!found;b++)for(unsigned a=(b+1)/2;a<=b&&!found;a++)if(gcd(a,b)==1){rows++;mpz_mul_ui(C,N,4UL*a*b);mpz_sqrt(K,C);mpz_mul(D,K,K);if(mpz_cmp(D,C)<0)mpz_add_ui(K,K,1);mpz_mul(D,K,K);mpz_sub(D,D,C);
  for(unsigned j=0;j<steps;j++){tests++;if(mpz_perfect_square_p(D)){squares++;mpz_sqrt(z,D);mpz_set_ui(den,2UL*a);mpz_sub(x,K,z);if(mpz_divisible_p(x,den)){mpz_divexact(x,x,den);if(verify(x,N)){found=1;break;}}mpz_add(x,K,z);if(mpz_divisible_p(x,den)){mpz_divexact(x,x,den);if(verify(x,N)){found=1;break;}}}
   mpz_addmul_ui(D,K,2);mpz_add_ui(D,D,1);mpz_add_ui(K,K,1);}}
 printf("weighted W=%u steps_per_row=%u rows=%llu tests=%llu square_discriminants=%llu cpu_seconds=%.6f found=%d\n",W,steps,(unsigned long long)rows,(unsigned long long)tests,(unsigned long long)squares,sec(st),found);mpz_clears(K,C,D,z,x,den,NULL);return found;
}
int main(void){mpz_t N;mpz_init_set_str(N,target,10);int found=weighted(N,256,256);if(!found)found=pm1(N,1000000,3000000);mpz_clear(N);return 0;}
