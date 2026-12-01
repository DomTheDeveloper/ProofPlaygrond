/* Exact rectangle rank: # (x,y) in [L,U] x [A,B], P(x)=y mod p^k.
 * Joint interval recursion, complete-period/permutation and affine shortcuts. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#define MAXD 32
static unsigned long nodes,cap=100000;
static void len(mpz_t n,const mpz_t l,const mpz_t u){mpz_sub(n,u,l);mpz_add_ui(n,n,1);if(mpz_sgn(n)<0)mpz_set_ui(n,0);}
/* signed Euclidean floor sum, sum_{0<=i<n} floor((a*i+b)/m). */
static void fs(mpz_t out,const mpz_t nn,const mpz_t mm,const mpz_t aa,const mpz_t bb){
 mpz_t n,m,a,b,q,t,z;mpz_inits(n,m,a,b,q,t,z,NULL);mpz_set(n,nn);mpz_set(m,mm);mpz_set(a,aa);mpz_set(b,bb);mpz_set_ui(out,0);
 while(mpz_sgn(n)>0){
  mpz_fdiv_qr(q,t,a,m);mpz_set(a,t);mpz_sub_ui(z,n,1);mpz_mul(z,z,n);mpz_fdiv_q_2exp(z,z,1);mpz_addmul(out,q,z);
  mpz_fdiv_qr(q,t,b,m);mpz_set(b,t);mpz_addmul(out,q,n);
  mpz_mul(t,a,n);mpz_add(t,t,b);if(mpz_cmp(t,m)<0)break;
  mpz_fdiv_qr(n,b,t,m);mpz_swap(m,a);
 }
 mpz_clears(n,m,a,b,q,t,z,NULL);
}
static int rank(mpz_t out,mpz_t *a,unsigned d,unsigned long p,unsigned k,const mpz_t L,const mpz_t U,const mpz_t A,const mpz_t B){
 if(++nodes>cap)return 0;
 mpz_set_ui(out,0);if(mpz_cmp(L,U)>0||mpz_cmp(A,B)>0)return 1;
 mpz_t D,nx,ny,q,r,z,tmp,tmp2,AA,BB,LL,UU,part;mpz_inits(D,nx,ny,q,r,z,tmp,tmp2,AA,BB,LL,UU,part,NULL);
 len(nx,L,U);len(ny,A,B);int ok=1;if(k==0){mpz_mul(out,nx,ny);goto done;}mpz_ui_pow_ui(D,p,k);
 /* Extract whole target periods. */
 mpz_fdiv_qr(q,r,ny,D);mpz_mul(out,nx,q);if(mpz_sgn(r)==0)goto done;
 mpz_mod(AA,A,D);mpz_add(BB,AA,r);mpz_sub_ui(BB,BB,1);mpz_set(ny,r);
 /* If polynomial is affine modulo D, use Euclidean quotient sums directly. */
 int affine=1,perm=1,even=1;for(unsigned i=2;i<=d;i++){if(!mpz_divisible_p(a[i],D))affine=0;if(!mpz_divisible_ui_p(a[i],p))perm=0;}
 if(d==0||mpz_divisible_ui_p(a[1],p))perm=0;
 for(unsigned i=1;i<=d;i+=2){mpz_mul_ui(tmp,a[i],2);if(!mpz_divisible_p(tmp,D))even=0;}
 if(affine){
  if(d)mpz_neg(tmp,a[1]);else mpz_set_ui(tmp,0);
  mpz_mul(z,tmp,L);mpz_sub(z,z,a[0]);mpz_add(tmp2,z,BB);fs(part,nx,D,tmp,tmp2);mpz_add(out,out,part);
  mpz_add(tmp2,z,AA);mpz_sub_ui(tmp2,tmp2,1);fs(part,nx,D,tmp,tmp2);mpz_sub(out,out,part);goto done;
 }
 /* Small remaining intervals: charge each evaluated position. */
 if(mpz_cmp_ui(nx,256)<=0){
  mpz_set(LL,L);while(mpz_cmp(LL,U)<=0){mpz_set(z,a[d]);for(unsigned j=d;j;j--){mpz_mul(z,z,LL);mpz_add(z,z,a[j-1]);mpz_mod(z,z,D);}mpz_sub(tmp,BB,z);mpz_fdiv_q(tmp,tmp,D);mpz_add(out,out,tmp);mpz_sub(tmp,AA,z);mpz_sub_ui(tmp,tmp,1);mpz_fdiv_q(tmp,tmp,D);mpz_sub(out,out,tmp);mpz_add_ui(LL,LL,1);}goto done;
 }
 /* Extract whole source periods; a regular polynomial permutes all prime powers. */
 mpz_fdiv_qr(q,r,nx,D);
 if(mpz_sgn(q)>0){
  if(perm)mpz_set(part,ny);else{
   /* Whole-period calls must not repeat this reduction. */
   if(mpz_cmp(nx,D)!=0){mpz_t zero,end;mpz_inits(zero,end,NULL);mpz_sub_ui(end,D,1);ok=rank(part,a,d,p,k,zero,end,AA,BB);mpz_clears(zero,end,NULL);if(!ok)goto done;}
   else goto branch;
  }
  mpz_addmul(out,q,part);if(!mpz_sgn(r))goto done;
  mpz_mod(LL,L,D);mpz_add(UU,LL,r);mpz_sub_ui(UU,UU,1);
  ok=rank(part,a,d,p,k,LL,UU,AA,BB);if(ok)mpz_add(out,out,part);goto done;
 }
 /* Exact reflection cancellation on the first half of a complete period. */
 if(even){
  mpz_t H,half,end,full,c0,ch,ev;mpz_inits(H,half,end,full,c0,ch,ev,NULL);mpz_set(H,D);
  /* If k>=2 and derivative coefficients divisible by p, D/p is a period. */
  if(k>=2){int shorter=1;for(unsigned i=1;i<=d;i++){mpz_mul_ui(tmp,a[i],i);if(!mpz_divisible_ui_p(tmp,p)){shorter=0;break;}}if(shorter)mpz_divexact_ui(H,H,p);}
  mpz_sub_ui(half,H,1);mpz_fdiv_q_2exp(half,half,1);
  if(mpz_sgn(L)==0&&mpz_cmp(U,half)==0){
   mpz_sub_ui(end,D,1);ok=rank(full,a,d,p,k,L,end,AA,BB);
   if(ok){mpz_divexact(tmp,D,H);mpz_divexact(full,full,tmp);
    /* count y in residual target interval congruent to P(0) */
    mpz_sub(tmp,BB,a[0]);mpz_fdiv_q(c0,tmp,D);mpz_sub(tmp,AA,a[0]);mpz_sub_ui(tmp,tmp,1);mpz_fdiv_q(tmp,tmp,D);mpz_sub(c0,c0,tmp);mpz_add(full,full,c0);
    if(mpz_even_p(H)){mpz_fdiv_q_2exp(half,H,1);mpz_set(ev,a[d]);for(unsigned j=d;j;j--){mpz_mul(ev,ev,half);mpz_add(ev,ev,a[j-1]);mpz_mod(ev,ev,D);}mpz_sub(tmp,BB,ev);mpz_fdiv_q(ch,tmp,D);mpz_sub(tmp,AA,ev);mpz_sub_ui(tmp,tmp,1);mpz_fdiv_q(tmp,tmp,D);mpz_sub(ch,ch,tmp);mpz_sub(full,full,ch);}
    mpz_divexact_ui(full,full,2);mpz_add(out,out,full);
   }
   mpz_clears(H,half,end,full,c0,ch,ev,NULL);goto done;
  }
  mpz_clears(H,half,end,full,c0,ch,ev,NULL);
 }
 branch: ;
 mpz_t b[MAXD+1],bin,rpow,pv,c0,lo,hi,yp,z2;mpz_inits(bin,rpow,pv,c0,lo,hi,yp,z2,NULL);for(unsigned i=0;i<=d;i++)mpz_init(b[i]);
 for(unsigned long s=0;s<p;s++){
  mpz_sub_ui(LL,L,s);mpz_cdiv_q_ui(LL,LL,p);mpz_sub_ui(UU,U,s);mpz_fdiv_q_ui(UU,UU,p);if(mpz_cmp(LL,UU)>0)continue;
  unsigned v=k;
  for(unsigned j=0;j<=d;j++){
   mpz_set_ui(b[j],0);for(unsigned i=j;i<=d;i++){mpz_bin_uiui(bin,i,j);mpz_ui_pow_ui(rpow,s,i-j);mpz_mul(tmp,bin,rpow);mpz_addmul(b[j],a[i],tmp);}
   mpz_ui_pow_ui(tmp,p,j);mpz_mul(b[j],b[j],tmp);mpz_mod(b[j],b[j],D);
   if(j&&mpz_sgn(b[j])){mpz_set(tmp,b[j]);unsigned w=0;while(w<v&&mpz_divisible_ui_p(tmp,p)){mpz_divexact_ui(tmp,tmp,p);w++;}if(w<v)v=w;}
  }
  mpz_ui_pow_ui(pv,p,v);mpz_mod(c0,b[0],pv);
  mpz_sub(lo,AA,c0);mpz_cdiv_q(lo,lo,pv);mpz_sub(hi,BB,c0);mpz_fdiv_q(hi,hi,pv);if(mpz_cmp(lo,hi)>0)continue;
  mpz_sub(b[0],b[0],c0);for(unsigned j=0;j<=d;j++)mpz_divexact(b[j],b[j],pv);
  ok=rank(part,b,d,p,k-v,LL,UU,lo,hi);if(!ok)break;mpz_add(out,out,part);
 }
 for(unsigned i=0;i<=d;i++){mpz_clear(b[i]);}
 mpz_clears(bin,rpow,pv,c0,lo,hi,yp,z2,NULL);
 done: mpz_clears(D,nx,ny,q,r,z,tmp,tmp2,AA,BB,LL,UU,part,NULL);return ok;
}
int main(int argc,char**argv){
 if(argc<10)return 2;
 unsigned long p=strtoul(argv[1],0,10),k=strtoul(argv[2],0,10),d=strtoul(argv[3],0,10);cap=strtoul(argv[4],0,10);if(p<2||p>97||k>4096||d>MAXD||!cap||argc!=(int)(d+10))return 2;
 mpz_t pp,a[MAXD+1],L,U,A,B,z;mpz_init_set_ui(pp,p);if(!mpz_probab_prime_p(pp,20))return 2;mpz_clear(pp);mpz_inits(L,U,A,B,z,NULL);
 for(unsigned i=0;i<=d;i++){mpz_init(a[i]);if(mpz_set_str(a[i],argv[5+i],10))return 2;}
 if(mpz_set_str(L,argv[d+6],10)||mpz_set_str(U,argv[d+7],10)||mpz_set_str(A,argv[d+8],10)||mpz_set_str(B,argv[d+9],10))return 2;
 if(rank(z,a,d,p,k,L,U,A,B))gmp_printf("%Zd %lu\n",z,nodes);else printf("LIMIT %lu\n",nodes);
 for(unsigned i=0;i<=d;i++){mpz_clear(a[i]);}
 mpz_clears(L,U,A,B,z,NULL);return 0;
}
