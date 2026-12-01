/* Weighted rank factor recovery. Include engine.c to reuse exact polygon counts.
 * Rows: N L U H M a b max_queries max_targets. Output status, factor (0 if none), query count, target count.
 * All exclusions are scoped to [L,U]. A proper gcd is a global factor witness.
 */
#define main polygon_main
#include "engine.c"
#undef main
static void eval(mpq_t t,const mpz_t N,const mpz_t x,unsigned long a,unsigned long b){mpz_t z;mpz_init(z);mpz_mul(z,x,x);mpz_mul_ui(z,z,a);mpz_addmul_ui(z,N,b);mpq_set_num(t,z);mpq_set_den(t,x);mpq_canonicalize(t);mpz_clear(z);}
static void hull(mpz_t kl,mpz_t kh,const mpz_t N,const mpz_t L,const mpz_t U,unsigned long a,unsigned long b){
 mpq_t f,g;mpq_inits(f,g,NULL);eval(f,N,L,a,b);eval(g,N,U,a,b);if(mpq_cmp(f,g)>0)mpq_swap(f,g);
 mpz_fdiv_q(kh,mpq_numref(g),mpq_denref(g));mpz_t t,u,v;mpz_inits(t,u,v,NULL);mpz_mul_ui(t,N,b);mpz_mul(u,L,L);mpz_mul_ui(u,u,a);mpz_mul(v,U,U);mpz_mul_ui(v,v,a);
 if(mpz_cmp(u,t)<=0&&mpz_cmp(t,v)<=0){mpz_mul_ui(t,t,a);mpz_mul_ui(t,t,4);mpz_sqrt(kl,t);mpz_mul(u,kl,kl);if(mpz_cmp(u,t)<0)mpz_add_ui(kl,kl,1);}else mpz_cdiv_q(kl,mpq_numref(f),mpq_denref(f));
 mpz_clears(t,u,v,NULL);mpq_clears(f,g,NULL);
}
static int decode(mpz_t f,const mpz_t N,const mpz_t L,const mpz_t U,const mpz_t K,unsigned long a,unsigned long b){
 mpz_t D,z,t,den;mpz_inits(D,z,t,den,NULL);mpz_mul(D,K,K);mpz_mul_ui(z,N,a);mpz_mul_ui(z,z,b);mpz_mul_ui(z,z,4);mpz_sub(D,D,z);int ok=0;
 if(mpz_sgn(D)>=0&&mpz_perfect_square_p(D)){mpz_sqrt(z,D);mpz_set_ui(den,a);mpz_mul_ui(den,den,2);for(int sign=-1;sign<=1;sign+=2){if(sign<0)mpz_sub(t,K,z);else mpz_add(t,K,z);if(!mpz_divisible_p(t,den))continue;mpz_divexact(t,t,den);if(mpz_cmp(t,L)>=0&&mpz_cmp(t,U)<=0&&mpz_divisible_p(N,t)){mpz_set(f,t);ok=1;break;}}}
 mpz_clears(D,z,t,den,NULL);return ok;
}
static int recover(mpz_t f,const mpz_t N,const mpz_t L,const mpz_t U,unsigned long H,unsigned long M,unsigned long a,unsigned long b,unsigned long maxq,unsigned long maxt,unsigned long *q,unsigned long *t){
 *q=*t=0;mpz_set_ui(f,0);if(H<1||H>1000000||M<1||M%H||H*H%M||!a||!b||mpz_cmp_ui(L,2)<0||mpz_cmp(L,U)>0||mpz_cmp(U,N)>=0)return -1;
 mpz_gcd_ui(f,N,M);if(mpz_cmp_ui(f,1)>0&&mpz_cmp(f,N)<0)return 2;if(mpz_cmp_ui(f,1)!=0){mpz_set_ui(f,0);return -1;}mpz_set_ui(f,0);
 mpz_t kl,kh,low,high,mid,C;mpz_inits(kl,kh,low,high,mid,C,NULL);hull(kl,kh,N,L,U,a,b);int rc=1;
 while(mpz_cmp(kl,kh)<=0){
   if(*q>=maxq)goto done;
   if(!count(C,N,L,U,U,H,M,a,b,kl,kh)){rc=-1;goto done;}++*q;
   if(!mpz_sgn(C)){rc=0;goto done;}if(*t>=maxt)goto done;
   mpz_set(low,kl);mpz_set(high,kh);
   while(mpz_cmp(low,high)<0){if(*q>=maxq)goto done;mpz_add(mid,low,high);mpz_fdiv_q_2exp(mid,mid,1);count(C,N,L,U,U,H,M,a,b,kl,mid);++*q;if(mpz_sgn(C))mpz_set(high,mid);else mpz_add_ui(low,mid,1);}
   ++*t;if(decode(f,N,L,U,low,a,b)){rc=2;goto done;}mpz_add_ui(kl,low,1);
 }
 rc=0;
 done:mpz_clears(kl,kh,low,high,mid,C,NULL);return rc;
}
int main(void){mpz_t N,L,U,f;mpz_inits(N,L,U,f,NULL);unsigned long H,M,a,b,maxq,maxt,q,t;while(gmp_scanf("%Zd %Zd %Zd %lu %lu %lu %lu %lu %lu",N,L,U,&H,&M,&a,&b,&maxq,&maxt)==9){int rc=recover(f,N,L,U,H,M,a,b,maxq,maxt,&q,&t);gmp_printf("%s %Zd %lu %lu\n",rc==2?"FOUND":rc==0?"EMPTY":rc==1?"LIMIT":"INVALID",f,q,t);}mpz_clears(N,L,U,f,NULL);return 0;}
