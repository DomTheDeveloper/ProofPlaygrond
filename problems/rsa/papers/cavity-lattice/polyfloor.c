/* Exact polynomial floor sums, C11/GMP. n D H degree c0 ... cd.
   Exact global finite-difference stride test; H<=1000000, degree<=64. */
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
#define MAXD 64
static void floors(mpz_t out,const mpz_t nn,const mpz_t mm,const mpz_t aa,const mpz_t bb){
 mpz_t n,m,a,b,q,t,v;mpz_inits(n,m,a,b,q,t,v,NULL);mpz_set(n,nn);mpz_set(m,mm);mpz_set(a,aa);mpz_set(b,bb);mpz_set_ui(out,0);
 for(;;){mpz_fdiv_qr(q,a,a,m);mpz_sub_ui(t,n,1);mpz_mul(t,t,n);mpz_divexact_ui(t,t,2);mpz_addmul(out,q,t);mpz_fdiv_qr(q,b,b,m);mpz_addmul(out,q,n);mpz_mul(v,a,n);mpz_add(v,v,b);if(mpz_cmp(v,m)<0)break;mpz_fdiv_qr(n,b,v,m);mpz_swap(a,m);}mpz_clears(n,m,a,b,q,t,v,NULL);
}
static void value_mod(mpz_t out,mpz_t *c,unsigned d,unsigned long r,const mpz_t D){
 mpz_mod(out,c[d],D);for(unsigned j=d;j>0;j--){mpz_mul_ui(out,out,r);mpz_add(out,out,c[j-1]);mpz_mod(out,out,D);}
}
static int stride_ok(mpz_t*c,unsigned d,unsigned long H,const mpz_t D){
 if(d<2)return 1;
 mpz_t z,a,b;mpz_inits(z,a,b,NULL);int ok=1;
 for(unsigned r=0;r<=d-2;r++){value_mod(z,c,d,r+2*H,D);value_mod(a,c,d,r+H,D);value_mod(b,c,d,r,D);mpz_submul_ui(z,a,2);mpz_add(z,z,b);if(!mpz_divisible_p(z,D)){ok=0;break;}}
 mpz_clears(z,a,b,NULL);return ok;
}
static int sumfloor(mpz_t ans,const mpz_t n,const mpz_t D,unsigned long H,unsigned d,mpz_t*c,unsigned long*visits){
 if(mpz_sgn(n)<0||mpz_sgn(D)<=0||!H||H>1000000||d>MAXD)return 0;
 if(!stride_ok(c,d,H,D))return 0;
 mpz_t A,B,k,S,R,F,T,choose;mpz_inits(A,B,k,S,R,F,T,choose,NULL);
 mpz_t v[MAXD+1];for(unsigned i=0;i<=d;i++){mpz_init_set(v[i],c[d]);for(unsigned j=d;j>0;j--){mpz_mul_ui(v[i],v[i],i);mpz_add(v[i],v[i],c[j-1]);}}
 mpz_set_ui(S,0);for(unsigned j=0;j<=d;j++){mpz_bin_ui(choose,n,j+1);mpz_addmul(S,choose,v[0]);for(unsigned i=0;i<d-j;i++)mpz_sub(v[i],v[i+1],v[i]);}for(unsigned i=0;i<=d;i++)mpz_clear(v[i]);
 mpz_set_ui(R,0);*visits=mpz_cmp_ui(n,H)<0?mpz_get_ui(n):H;
 for(unsigned long r=0;r<*visits;r++){
  mpz_sub_ui(k,n,r+1);mpz_fdiv_q_ui(k,k,H);mpz_add_ui(k,k,1);
  value_mod(A,c,d,r,D);value_mod(B,c,d,r+H,D);mpz_sub(B,B,A);mpz_mod(B,B,D);
  mpz_sub_ui(T,k,1);mpz_mul(T,T,k);mpz_divexact_ui(T,T,2);mpz_mul(T,T,B);mpz_addmul(T,A,k);floors(F,k,D,B,A);mpz_submul(T,D,F);mpz_add(R,R,T);
 }
 mpz_sub(S,S,R);if(!mpz_divisible_p(S,D)){abort();}mpz_divexact(ans,S,D);mpz_clears(A,B,k,S,R,F,T,choose,NULL);return 1;
}
int main(void){mpz_t n,D,out,c[MAXD+1];mpz_inits(n,D,out,NULL);for(unsigned j=0;j<=MAXD;j++)mpz_init(c[j]);unsigned long H,v;unsigned d;while(gmp_scanf("%Zd %Zd %lu %u",n,D,&H,&d)==4){if(d>MAXD){puts("INVALID");break;}for(unsigned j=0;j<=d;j++)if(gmp_scanf("%Zd",c[j])!=1)return 1;if(sumfloor(out,n,D,H,d,c,&v))gmp_printf("%Zd %lu\n",out,v);else puts("INVALID");}for(unsigned j=0;j<=MAXD;j++)mpz_clear(c[j]);mpz_clears(n,D,out,NULL);return 0;}
