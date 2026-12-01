/* Exact Taylor strip count (explicit source scan, not implicit).
 * N L U degree M cap. Degree must be even, 0..64; x count <= cap.
 * All arithmetic GMP. Product congruence xy=N mod M, with gcd(N,M)=1.
 * Output total, exact divisor count, source positions, or LIMIT/INVALID.
 */
#include <gmp.h>
#include <stdio.h>
#include <limits.h>
static int scan(mpz_t total,mpz_t exact,const mpz_t N,const mpz_t L,const mpz_t U,unsigned long d,unsigned long M,unsigned long cap,unsigned long *visited){
 if(mpz_cmp_ui(L,2)<0||mpz_cmp(L,U)>0||mpz_cmp(U,N)>=0||d>64||(d&1)||M<1||mpz_gcd_ui(NULL,N,M)!=1)return -1;
 mpz_t len,x,u,upow,lpow,up,down,num,den,y0,inv,z1,z2,mod,t;mpz_inits(len,x,u,upow,lpow,up,down,num,den,y0,inv,z1,z2,mod,t,NULL);
 mpz_sub(len,U,L);mpz_add_ui(len,len,1);int rc=0;*visited=0;mpz_set_ui(total,0);mpz_set_ui(exact,0);
 if(mpz_cmp_ui(len,cap)>0){rc=1;goto done;}
 mpz_pow_ui(lpow,L,d+2);mpz_set_ui(mod,M);mpz_set(x,L);mpz_set_ui(u,0);
 for(unsigned long i=0;i<mpz_get_ui(len);i++,mpz_add_ui(x,x,1),mpz_add_ui(u,u,1)){
  ++*visited;if(M==1)mpz_set_ui(y0,0);else{if(!mpz_invert(inv,x,mod))continue;mpz_mul(y0,N,inv);mpz_mod(y0,y0,mod);}
  /* x*T_d=N(1+(u/L)^(d+1)); x*T_(d+1)=N(1-(u/L)^(d+2)). Common denominator x*L^(d+2). */
  mpz_pow_ui(upow,u,d+1);mpz_mul(t,upow,L);mpz_add(up,lpow,t);mpz_mul(up,up,N);
  mpz_mul(t,upow,u);mpz_sub(down,lpow,t);mpz_mul(down,down,N);
  mpz_mul(den,lpow,x);mpz_mul(num,den,y0);mpz_sub(up,up,num);mpz_sub(down,down,num);mpz_mul_ui(den,den,M);
  mpz_fdiv_q(z1,up,den);mpz_cdiv_q(z2,down,den);mpz_sub(t,z1,z2);mpz_add_ui(t,t,1);mpz_add(total,total,t);
  if(mpz_divisible_p(N,x))mpz_add_ui(exact,exact,1);
 }
 done: mpz_clears(len,x,u,upow,lpow,up,down,num,den,y0,inv,z1,z2,mod,t,NULL);return rc;
}
int main(void){mpz_t N,L,U,C,D;mpz_inits(N,L,U,C,D,NULL);unsigned long d,M,cap,v;while(gmp_scanf("%Zd %Zd %Zd %lu %lu %lu",N,L,U,&d,&M,&cap)==6){int rc=scan(C,D,N,L,U,d,M,cap,&v);if(rc<0)puts("INVALID");else if(rc)puts("LIMIT");else gmp_printf("%Zd %Zd %lu\n",C,D,v);}mpz_clears(N,L,U,C,D,NULL);return 0;}
