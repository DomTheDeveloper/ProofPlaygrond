/* Weighted discriminant wheel, public RSA-280 and user-supplied test targets.
   Usage: tip_sieve N W steps intervals.tsv. All candidates verified by division.
   C11/GMP. Wheel M=6720; cached by C mod M; extra odd prime filters. */
#include <stdio.h>
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#define M 6720u
#define NP 11
static const unsigned primes[NP]={11,13,17,19,23,29,31,37,41,43,47};
static unsigned char ok64[64],ok3[3],ok5[5],ok7[7],qr[NP][47];
static uint16_t *cache[M];static unsigned sizes[M];
static unsigned gcd(unsigned a,unsigned b){while(b){unsigned t=a%b;a=b;b=t;}return a;}
static void wheel(unsigned c){if(cache[c])return;uint16_t *v=malloc(M*sizeof(*v));if(!v)abort();unsigned k=0;
 for(unsigned r=0;r<M;r++){unsigned t=r*r+M-c;if(ok64[t%64]&&ok3[t%3]&&ok5[t%5]&&ok7[t%7])v[k++]=(uint16_t)r;}
 cache[c]=v;sizes[c]=k;}
static int split(const mpz_t f,const mpz_t N){if(mpz_cmp_ui(f,1)<=0||mpz_cmp(f,N)>=0||!mpz_divisible_p(N,f))return 0;mpz_t q,t;mpz_inits(q,t,NULL);mpz_divexact(q,N,f);mpz_mul(t,f,q);if(mpz_cmp(t,N))abort();gmp_printf("FOUND p=%Zd q=%Zd\n",f,q);mpz_clears(q,t,NULL);return 1;}
int main(int argc,char **argv){if(argc!=5)return 2;unsigned W=(unsigned)strtoul(argv[2],NULL,10),steps=(unsigned)strtoul(argv[3],NULL,10);if(!W||W>2048||!steps||steps>100000000)return 2;
 FILE *out=fopen(argv[4],"w");if(!out)return 2;
 mpz_t N,C,K0,K,D,Z,x,den,Kmax,lo,hi,root,t;mpz_inits(N,C,K0,K,D,Z,x,den,Kmax,lo,hi,root,t,NULL);if(mpz_set_str(N,argv[1],10)||mpz_cmp_ui(N,4)<0)return 2;
 for(unsigned r=0;r<64;r++)ok64[r*r%64]=1;
 for(unsigned r=0;r<3;r++)ok3[r*r%3]=1;
 for(unsigned r=0;r<5;r++)ok5[r*r%5]=1;
 for(unsigned r=0;r<7;r++)ok7[r*r%7]=1;
 for(unsigned j=0;j<NP;j++)for(unsigned r=0;r<primes[j];r++)qr[j][r*r%primes[j]]=1;
 uint64_t rows=0,raw=0,base=0,final=0,squares=0;int found=0;clock_t start=clock();
 for(unsigned b=1;b<=W&&!found;b++)for(unsigned a=(b+1)/2;a<=b&&!found;a++)if(gcd(a,b)==1){rows++;raw+=steps;mpz_mul_ui(C,N,4UL*a*b);mpz_sqrt(K0,C);mpz_mul(D,K0,K0);if(mpz_cmp(D,C)<0)mpz_add_ui(K0,K0,1);
  /* Exact integer x range satisfying a*x+b*N/x <= Kmax. */
  mpz_add_ui(Kmax,K0,steps-1);mpz_mul(D,Kmax,Kmax);mpz_sub(D,D,C);mpz_sqrt(root,D);mpz_set_ui(den,2UL*a);mpz_sub(t,Kmax,root);mpz_cdiv_q(lo,t,den);mpz_add(t,Kmax,root);mpz_fdiv_q(hi,t,den);gmp_fprintf(out,"%Zd\t%Zd\n",lo,hi);
  unsigned cm=(unsigned)mpz_fdiv_ui(C,M),km=(unsigned)mpz_fdiv_ui(K0,M),cr[NP],kr[NP];wheel(cm);for(unsigned z=0;z<NP;z++){cr[z]=(unsigned)mpz_fdiv_ui(C,primes[z]);kr[z]=(unsigned)mpz_fdiv_ui(K0,primes[z]);}
  for(unsigned z=0;z<sizes[cm]&&!found;z++){unsigned j=(cache[cm][z]+M-km)%M;for(;j<steps&&!found;j+=M){base++;unsigned s=0;for(;s<NP;s++){unsigned p=primes[s],r=(kr[s]+j%p)%p;if(!qr[s][(r*r+p-cr[s])%p])break;}if(s!=NP)continue;final++;mpz_add_ui(K,K0,j);mpz_mul(D,K,K);mpz_sub(D,D,C);if(!mpz_perfect_square_p(D))continue;squares++;mpz_sqrt(Z,D);mpz_sub(x,K,Z);if(mpz_divisible_p(x,den)){mpz_divexact(x,x,den);if(split(x,N)){found=1;break;}}mpz_add(x,K,Z);if(mpz_divisible_p(x,den)){mpz_divexact(x,x,den);if(split(x,N)){found=1;break;}}}}
 }
 printf("rows=%llu raw=%llu base=%llu final=%llu squares=%llu found=%d cpu_seconds=%.6f\n",(unsigned long long)rows,(unsigned long long)raw,(unsigned long long)base,(unsigned long long)final,(unsigned long long)squares,found,(double)(clock()-start)/CLOCKS_PER_SEC);
 for(unsigned i=0;i<M;i++){free(cache[i]);}
 fclose(out);mpz_clears(N,C,K0,K,D,Z,x,den,Kmax,lo,hi,root,t,NULL);return 0;}
