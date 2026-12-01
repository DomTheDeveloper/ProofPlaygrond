/* Exact polygon lattice count and weighted rank constraints. C11/GMP, LP64.
 * N L U V H M a b Klo Khi; a=b=0 disables weighted bounds.
 * H|M|H^2, H<=1000000, gcd(N,M)=1. V restricts prefix, fixed L,U geometry.
 */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <limits.h>
#include <assert.h>
#if ULONG_MAX < 1000000000000UL
#error LP64 required
#endif
#define MAXLINES 8
#define MAXCUTS 64
typedef struct {mpz_t a,b,d;} line;
static void init(line *l){mpz_inits(l->a,l->b,l->d,NULL);}
static void clear(line *l){mpz_clears(l->a,l->b,l->d,NULL);}
static void floors(mpz_t out,const mpz_t nn,const mpz_t mm,const mpz_t aa,const mpz_t bb){
 mpz_t n,m,a,b,q,t,v;mpz_inits(n,m,a,b,q,t,v,NULL);mpz_set(n,nn);mpz_set(m,mm);mpz_set(a,aa);mpz_set(b,bb);mpz_set_ui(out,0);
 for(;;){mpz_fdiv_qr(q,a,a,m);mpz_sub_ui(t,n,1);mpz_mul(t,t,n);mpz_divexact_ui(t,t,2);mpz_addmul(out,q,t);mpz_fdiv_qr(q,b,b,m);mpz_addmul(out,q,n);mpz_mul(v,a,n);mpz_add(v,v,b);if(mpz_cmp(v,m)<0)break;mpz_fdiv_qr(n,b,v,m);mpz_swap(a,m);}mpz_clears(n,m,a,b,q,t,v,NULL);
}
static void chord(line*l,const mpz_t N,const mpz_t L,const mpz_t U){mpz_neg(l->a,N);mpz_add(l->b,L,U);mpz_mul(l->b,l->b,N);mpz_mul(l->d,L,U);}
/* tangent at c/2: 4N(c-x)/c^2 */
static void tangent(line*l,const mpz_t N,const mpz_t c){mpz_mul_ui(l->a,N,4);mpz_mul(l->b,l->a,c);mpz_neg(l->a,l->a);mpz_mul(l->d,c,c);}
static void weighted(line*l,unsigned long a,unsigned long b,const mpz_t K){mpz_set_ui(l->a,a);mpz_neg(l->a,l->a);mpz_set(l->b,K);mpz_set_ui(l->d,b);}
static int cmp_at(const line*l,const line*r,const mpz_t x){mpz_t a,b;mpz_inits(a,b,NULL);mpz_mul(a,l->a,x);mpz_add(a,a,l->b);mpz_mul(a,a,r->d);mpz_mul(b,r->a,x);mpz_add(b,b,r->b);mpz_mul(b,b,l->d);int c=mpz_cmp(a,b);mpz_clears(a,b,NULL);return c;}
static void add_cut(mpz_t *cuts,int *n,const mpz_t t,const mpz_t L,const mpz_t end){if(mpz_cmp(t,L)>0&&mpz_cmp(t,end)<0){assert(*n<MAXCUTS);mpz_set(cuts[(*n)++],t);}}
static void crossing(mpz_t *cuts,int *n,const line*l,const line*r,const mpz_t L,const mpz_t end){
 mpz_t A,B,t;mpz_inits(A,B,t,NULL);mpz_mul(A,l->a,r->d);mpz_submul(A,r->a,l->d);mpz_mul(B,r->b,l->d);mpz_submul(B,l->b,r->d);
 if(mpz_sgn(A)){mpz_fdiv_q(t,B,A);add_cut(cuts,n,t,L,end);mpz_add_ui(t,t,1);add_cut(cuts,n,t,L,end);}mpz_clears(A,B,t,NULL);
}
static void line_sum(mpz_t out,const line*l,const mpz_t n,const mpz_t x0,unsigned long H,const mpz_t y0,const mpz_t y1,unsigned long M,int sign){
 mpz_t a,b,d;mpz_inits(a,b,d,NULL);mpz_mul_ui(a,l->a,H);mpz_submul(a,l->d,y1);mpz_mul(b,l->a,x0);mpz_add(b,b,l->b);mpz_submul(b,l->d,y0);mpz_mul_ui(d,l->d,M);if(sign<0){mpz_neg(a,a);mpz_neg(b,b);}floors(out,n,d,a,b);mpz_clears(a,b,d,NULL);
}
static void segment(mpz_t total,const mpz_t N,const mpz_t L,const mpz_t U,const line*lo,const line*hi,unsigned long H,unsigned long M){
 mpz_t x0,n,mod,inv,y0,y1,t,s1,s2;mpz_inits(x0,n,mod,inv,y0,y1,t,s1,s2,NULL);mpz_set_ui(mod,M);unsigned long start=mpz_fdiv_ui(L,H);
 /* Iterate only residues that have a representative in [L,U]. */
 mpz_sub(t,U,L);mpz_add_ui(t,t,1);unsigned long nbranches=mpz_cmp_ui(t,H)<0?mpz_get_ui(t):H;
 for(unsigned long off=0;off<nbranches;off++){
  unsigned long r=(start+off)%H;mpz_add_ui(x0,L,off);
  if(M==1){mpz_set_ui(y0,0);mpz_set_ui(y1,0);}else{
   mpz_set_ui(t,r);if(!mpz_invert(inv,x0,mod))continue;
   mpz_mul(y0,N,inv);mpz_mod(y0,y0,mod);mpz_mul(y1,y0,inv);mpz_mul_ui(y1,y1,H);mpz_neg(y1,y1);mpz_mod(y1,y1,mod);
  }
  mpz_sub(n,U,x0);mpz_fdiv_q_ui(n,n,H);mpz_add_ui(n,n,1);
  line_sum(s1,hi,n,x0,H,y0,y1,M,1);line_sum(s2,lo,n,x0,H,y0,y1,M,-1);
  mpz_add(total,total,s1);mpz_add(total,total,s2);mpz_add(total,total,n);
 }
 mpz_clears(x0,n,mod,inv,y0,y1,t,s1,s2,NULL);
}
static int count(mpz_t out,const mpz_t N,const mpz_t L,const mpz_t U,const mpz_t V,unsigned long H,unsigned long M,unsigned long a,unsigned long b,const mpz_t Klo,const mpz_t Khi){
 if(H<1||H>1000000||M<1||M%H||H*H%M||mpz_gcd_ui(NULL,N,M)!=1||mpz_cmp_ui(L,2)<0||mpz_cmp(L,V)>0||mpz_cmp(V,U)>0||mpz_cmp(U,N)>=0||((a==0)!=(b==0)))return 0;
 mpz_set_ui(out,0);if(a&&mpz_cmp(Klo,Khi)>0)return 1;
 line ls[MAXLINES];for(int i=0;i<MAXLINES;i++)init(ls+i);
 chord(ls,N,L,U);mpz_t c,end,z;mpz_inits(c,end,z,NULL);mpz_mul_ui(c,L,2);tangent(ls+1,N,c);mpz_add(c,L,U);tangent(ls+2,N,c);mpz_mul_ui(c,U,2);tangent(ls+3,N,c);
 int nl=4,nu=1;if(a){weighted(ls+4,a,b,Klo);weighted(ls+5,a,b,Khi);nl=6;nu=2;}
 /* index 0 and 5 are upper lines; 1,2,3,4 lower lines. */
 (void)nu;mpz_t cuts[MAXCUTS];for(int i=0;i<MAXCUTS;i++)mpz_init(cuts[i]);mpz_set(cuts[0],L);mpz_add_ui(end,V,1);mpz_set(cuts[1],end);int n=2;
 for(int i=0;i<nl;i++)for(int j=i+1;j<nl;j++)crossing(cuts,&n,ls+i,ls+j,L,end);
 for(int i=1;i<n;i++)for(int j=i;j>0&&mpz_cmp(cuts[j],cuts[j-1])<0;j--)mpz_swap(cuts[j],cuts[j-1]);
 for(int i=0;i<n-1;i++){if(mpz_cmp(cuts[i],cuts[i+1])==0)continue;mpz_sub_ui(z,cuts[i+1],1);int lo=1,hi=0;
  for(int j=2;j<=3+(a!=0);j++)if(cmp_at(ls+j,ls+lo,cuts[i])>0)lo=j;
  if(a&&cmp_at(ls+5,ls,cuts[i])<0)hi=5;
  if(cmp_at(ls+lo,ls+hi,cuts[i])>0)continue;
  segment(out,N,cuts[i],z,ls+lo,ls+hi,H,M);
 }
 for(int i=0;i<MAXCUTS;i++)mpz_clear(cuts[i]);
 for(int i=0;i<MAXLINES;i++)clear(ls+i);
 mpz_clears(c,end,z,NULL);return 1;
}
int main(void){mpz_t N,L,U,V,Klo,Khi,C;mpz_inits(N,L,U,V,Klo,Khi,C,NULL);unsigned long H,M,a,b;
 while(gmp_scanf("%Zd %Zd %Zd %Zd %lu %lu %lu %lu %Zd %Zd",N,L,U,V,&H,&M,&a,&b,Klo,Khi)==10){if(count(C,N,L,U,V,H,M,a,b,Klo,Khi))gmp_printf("%Zd\n",C);else puts("INVALID");}
 mpz_clears(N,L,U,V,Klo,Khi,C,NULL);return 0;}
