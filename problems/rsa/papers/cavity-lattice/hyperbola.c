/* Count xy=N mod 2^k in a rectangle for odd N. Exact if modulus exceeds all possible product defects. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
static unsigned long nodes,cap;
static mpz_t witness;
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
static int rec(mpz_t out,const mpz_t N,unsigned k,unsigned s,const mpz_t r,const mpz_t t,const mpz_t L,const mpz_t U,const mpz_t A,const mpz_t B){
 if(++nodes>cap)return 0;
 mpz_set_ui(out,0);mpz_t H,l,u,a,b,m,z,z2,nn,c,inv,aa,bb,rr,tt,part;
 mpz_inits(H,l,u,a,b,m,z,z2,nn,c,inv,aa,bb,rr,tt,part,NULL);int ok=1;mpz_setbit(H,s);
 mpz_sub(l,L,r);mpz_cdiv_q(l,l,H);mpz_sub(u,U,r);mpz_fdiv_q(u,u,H);if(mpz_cmp(l,u)>0)goto done;
 mpz_sub(a,A,t);mpz_cdiv_q(a,a,H);mpz_sub(b,B,t);mpz_fdiv_q(b,b,H);if(mpz_cmp(a,b)>0)goto done;
 if(2*s>=k){
  mpz_setbit(m,k-s);mpz_mul(c,r,t);mpz_sub(c,N,c);mpz_divexact(c,c,H);
  if(k==s){mpz_sub(z,u,l);mpz_add_ui(z,z,1);mpz_sub(z2,b,a);mpz_add_ui(z2,z2,1);mpz_mul(out,z,z2);}
  else{
   if(!mpz_invert(inv,r,m)){ok=0;goto done;}
   /* v = (c-tu)/r mod m. */
   mpz_mul(aa,t,inv);mpz_mod(aa,aa,m);mpz_mul(bb,c,inv);mpz_neg(bb,bb);mpz_addmul(bb,aa,l);
   mpz_sub(nn,u,l);mpz_add_ui(nn,nn,1);
   mpz_add(z,bb,b);fs(out,nn,m,aa,z);mpz_add(z,bb,a);mpz_sub_ui(z,z,1);fs(z2,nn,m,aa,z);mpz_sub(out,out,z2);
  }
  if(mpz_sgn(out)>0&&mpz_cmp(l,u)==0){mpz_mul(z,H,l);mpz_add(z,z,r);mpz_gcd(z2,N,z);if(mpz_cmp_ui(z2,1)>0&&mpz_cmp(z2,N)<0)mpz_set(witness,z2);}
  goto done;
 }
 for(unsigned bit=0;bit<2;bit++){
  mpz_set(rr,r);if(bit)mpz_add(rr,rr,H);mpz_mul(z,rr,t);mpz_sub(z,N,z);mpz_divexact(z,z,H);
  mpz_set(tt,t);if(mpz_odd_p(z))mpz_add(tt,tt,H);
  if(!rec(part,N,k,s+1,rr,tt,L,U,A,B)){ok=0;break;}mpz_add(out,out,part);
 }
 done:mpz_clears(H,l,u,a,b,m,z,z2,nn,c,inv,aa,bb,rr,tt,part,NULL);return ok;
}
int main(int argc,char **argv){
 if(argc!=8)return 2;
 unsigned k=strtoul(argv[1],0,10);cap=strtoul(argv[2],0,10);if(k<1||k>4096||cap==0)return 2;
 mpz_t N,L,U,A,B,one,z,D,nx,ny,q,r,odd,part,tmp;mpz_inits(N,L,U,A,B,one,z,D,nx,ny,q,r,odd,part,tmp,witness,NULL);mpz_set_ui(one,1);mpz_setbit(D,k);
 if(mpz_set_str(N,argv[3],10)||mpz_set_str(L,argv[4],10)||mpz_set_str(U,argv[5],10)||mpz_set_str(A,argv[6],10)||mpz_set_str(B,argv[7],10)||mpz_even_p(N)||mpz_sgn(N)<=0)return 2;
 int ok=1;
 if(mpz_cmp(L,U)<=0&&mpz_cmp(A,B)<=0){
  /* Complete periods on either axis: bijection among odd residues. */
  mpz_sub(nx,U,L);mpz_add_ui(nx,nx,1);mpz_sub(ny,B,A);mpz_add_ui(ny,ny,1);
  mpz_fdiv_qr(q,r,nx,D);mpz_add_ui(tmp,B,1);mpz_fdiv_q_2exp(odd,tmp,1);mpz_fdiv_q_2exp(tmp,A,1);mpz_sub(odd,odd,tmp);mpz_addmul(z,q,odd);
  mpz_mul(tmp,q,D);mpz_add(L,L,tmp);
  if(mpz_sgn(r)){
   mpz_fdiv_qr(q,r,ny,D);mpz_add_ui(tmp,U,1);mpz_fdiv_q_2exp(odd,tmp,1);mpz_fdiv_q_2exp(tmp,L,1);mpz_sub(odd,odd,tmp);mpz_addmul(z,q,odd);mpz_mul(tmp,q,D);mpz_add(A,A,tmp);
   if(mpz_sgn(r)){ok=rec(part,N,k,1,one,one,L,U,A,B);if(ok)mpz_add(z,z,part);}
  }
 }
 if(ok)gmp_printf("%Zd %lu %Zd\n",z,nodes,witness);else gmp_printf("LIMIT %lu %Zd\n",nodes,witness);
 mpz_clears(N,L,U,A,B,one,z,D,nx,ny,q,r,odd,part,tmp,witness,NULL);return 0;
}
