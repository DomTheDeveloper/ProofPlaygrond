/* Bostan-Gaudry-Schost style arithmetic-progression product evaluation.
 * Exact interval exclusion or verified split; GMP C11, LP64.
 * Input: N L B stride (B power of two, interval AP length B^2).
 * Denominator nonunits reveal a factor or return LIMIT, never EMPTY.
 */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <string.h>
#include <limits.h>
#include <assert.h>
typedef mpz_t Z;
static Z* arr(size_t n){Z *p=malloc(n*sizeof(Z));if(!p)abort();for(size_t i=0;i<n;i++)mpz_init(p[i]);return p;}
static void clr(Z*p,size_t n){for(size_t i=0;i<n;i++)mpz_clear(p[i]);free(p);}
static void mm(mpz_ptr r,mpz_srcptr a,mpz_srcptr b,mpz_srcptr N){mpz_mul(r,a,b);mpz_mod(r,r,N);}
static int proper(mpz_srcptr x,mpz_srcptr N){return mpz_cmp_ui(x,1)>0&&mpz_cmp(x,N)<0&&mpz_divisible_p(N,x);}
static int inverse(mpz_ptr out,mpz_srcptr a,mpz_srcptr N,mpz_ptr witness){if(mpz_invert(out,a,N))return 1;mpz_gcd(witness,a,N);return 0;}
/* Batch inverses: return 0 on nonunits and identify a proper gcd if possible. */
static int inverses(Z *out,Z *a,size_t n,mpz_srcptr N,mpz_ptr witness){Z *pre=arr(n+1);mpz_set_ui(pre[0],1);for(size_t i=0;i<n;i++)mm(pre[i+1],pre[i],a[i],N);mpz_t t;mpz_init(t);int ok=inverse(t,pre[n],N,witness);if(ok){for(size_t i=n;i-->0;){mm(out[i],t,pre[i],N);mm(t,t,a[i],N);}}else if(!proper(witness,N)){for(size_t i=0;i<n;i++){mpz_gcd(witness,a[i],N);if(proper(witness,N))break;}}mpz_clear(t);clr(pre,n+1);return ok;}
/* Nonnegative Kronecker packing: exact coefficient convolution modulo N. */
static void conv_slice(Z *out,size_t first,size_t count,Z *a,size_t na,Z *b,size_t nb,mpz_srcptr N){size_t bits=mpz_sizeinbase(N,2),m=na<nb?na:nb,extra=0;for(size_t x=m;x;x>>=1)extra++;size_t chunk=(2*bits+extra+7)/8;size_t la=chunk*na,lb=chunk*nb,lc=chunk*(na+nb);unsigned char *A=calloc(la,1),*B=calloc(lb,1),*C=calloc(lc,1);if(!A||!B||!C)abort();size_t len;for(size_t j=0;j<na;j++)mpz_export(A+j*chunk,&len,-1,1,0,0,a[j]);for(size_t j=0;j<nb;j++)mpz_export(B+j*chunk,&len,-1,1,0,0,b[j]);mpz_t x,y,z;mpz_inits(x,y,z,NULL);mpz_import(x,la,-1,1,0,0,A);mpz_import(y,lb,-1,1,0,0,B);mpz_mul(z,x,y);mpz_export(C,&len,-1,1,0,0,z);if(len>lc)abort();for(size_t j=0;j<count;j++){mpz_import(out[j],chunk,-1,1,0,0,C+(first+j)*chunk);mpz_mod(out[j],out[j],N);}mpz_clears(x,y,z,NULL);free(A);free(B);free(C);}
/* Given values f(0),...,f(d), evaluate f(t),...,f(t+k-1). */
static int shift(Z*out,Z *v,size_t d,mpz_srcptr t,size_t k,mpz_srcptr N,Z witness){size_t n=d+k;Z *den=arr(n),*inv=arr(n),*fac=arr(d+1),*ifac=arr(d+1),*w=arr(d+1);mpz_t z,p;mpz_inits(z,p,NULL);int ok=0;mpz_set_ui(fac[0],1);for(size_t j=1;j<=d;j++){mpz_mul_ui(fac[j],fac[j-1],j);mpz_mod(fac[j],fac[j],N);}if(!inverse(ifac[d],fac[d],N,witness)){if(!proper(witness,N)){for(size_t j=2;j<=d;j++){mpz_set_ui(z,j);mpz_gcd(witness,z,N);if(proper(witness,N))break;}}goto done;}for(size_t j=d;j>0;j--){mpz_mul_ui(ifac[j-1],ifac[j],j);mpz_mod(ifac[j-1],ifac[j-1],N);}for(size_t j=0;j<=d;j++){mm(w[j],ifac[j],ifac[d-j],N);mm(w[j],w[j],v[j],N);if((d-j)&1){mpz_neg(w[j],w[j]);mpz_mod(w[j],w[j],N);}}
 mpz_sub_ui(z,t,d);for(size_t j=0;j<n;j++){mpz_mod(den[j],z,N);mpz_add_ui(z,z,1);}if(!inverses(inv,den,n,N,witness))goto done;
 conv_slice(out,d,k,w,d+1,inv,n,N);mpz_set_ui(p,1);for(size_t j=0;j<=d;j++)mm(p,p,den[j],N);for(size_t i=0;i<k;i++){mm(out[i],out[i],p,N);if(i+1<k){mm(p,p,den[d+i+1],N);mm(p,p,inv[i],N);}}ok=1;
 done:mpz_clears(z,p,NULL);clr(den,n);clr(inv,n);clr(fac,d+1);clr(ifac,d+1);clr(w,d+1);return ok;}
/* Product of terms L+stride*j, 0<=j<B^2. */
static int product(mpz_ptr out,mpz_ptr witness,mpz_srcptr N,mpz_srcptr L,unsigned long B,mpz_srcptr stride){mpz_t S,invB,t,z,g,start,tmp;mpz_inits(S,invB,t,z,g,start,tmp,NULL);int status=2;mpz_mul_ui(S,stride,B);mpz_mod(S,S,N);if(!inverse(invB,S,N,witness)){status=proper(witness,N)?1:2;goto done;}
 Z *v=arr(2);mpz_mod(v[0],L,N);mpz_add(v[1],L,S);mpz_mod(v[1],v[1],N);size_t d=1;
 while(d<B){Z *a=arr(2*d+1),*b=arr(2*d+1);for(size_t j=0;j<=d;j++)mpz_set(a[j],v[j]);mpz_set_ui(t,d+1);int ok=shift(a+d+1,v,d,t,d,N,witness);if(ok){mpz_mul_ui(t,stride,d);mm(t,t,invB,N);ok=shift(b,v,d,t,2*d+1,N,witness);}if(ok)for(size_t j=0;j<=2*d;j++)mm(a[j],a[j],b[j],N);clr(b,2*d+1);clr(v,d+1);if(!ok){clr(a,2*d+1);status=proper(witness,N)?1:2;goto done;}v=a;d*=2;}
 mpz_set_ui(out,1);for(size_t j=0;j<B;j++)mm(out,out,v[j],N);mpz_gcd(g,out,N);if(mpz_cmp_ui(g,1)==0){status=0;}else if(proper(g,N)){mpz_set(witness,g);status=1;}else{status=2;for(size_t j=0;j<B;j++){mpz_gcd(g,v[j],N);if(proper(g,N)){mpz_set(witness,g);status=1;break;}if(mpz_cmp(g,N)==0){mpz_mul_ui(start,stride,j*B);mpz_add(start,start,L);for(size_t i=0;i<B;i++){mpz_gcd(g,start,N);if(proper(g,N)){mpz_set(witness,g);status=1;break;}mpz_add(start,start,stride);}if(status==1)break;}}}clr(v,B+1);
 done:mpz_clears(S,invB,t,z,g,start,tmp,NULL);return status;}
static int direct(mpz_ptr out,mpz_ptr witness,mpz_srcptr N,mpz_srcptr L,unsigned long B,mpz_srcptr stride){mpz_t x,g;mpz_inits(x,g,NULL);mpz_set(x,L);mpz_set_ui(out,1);uint64_t length=(uint64_t)B*B;for(uint64_t j=0;j<length;j++){mm(out,out,x,N);mpz_add(x,x,stride);}mpz_gcd(g,out,N);int rc=2;if(mpz_cmp_ui(g,1)==0)rc=0;else if(proper(g,N)){mpz_set(witness,g);rc=1;}else{mpz_set(x,L);for(uint64_t j=0;j<length;j++){mpz_gcd(g,x,N);if(proper(g,N)){mpz_set(witness,g);rc=1;break;}mpz_add(x,x,stride);}}mpz_clears(x,g,NULL);return rc;}
int main(int argc,char **argv){int slow=argc>1&&!strcmp(argv[1],"direct");mpz_t N,L,S,P,f;mpz_inits(N,L,S,P,f,NULL);unsigned long B;while(gmp_scanf("%Zd %Zd %lu %Zd",N,L,&B,S)==4){if(B<1||B>65536||(B&(B-1))||mpz_cmp_ui(N,2)<0||mpz_sgn(S)<=0||mpz_sgn(L)<=0){puts("INVALID");continue;}mpz_set_ui(f,0);mpz_set_ui(P,0);double st=(double)clock()/CLOCKS_PER_SEC;int r=slow?direct(P,f,N,L,B,S):product(P,f,N,L,B,S);gmp_printf("%s %Zd %Zd %.9f\n",r==0?"EMPTY":r==1?"FOUND":"LIMIT",P,f,(double)clock()/CLOCKS_PER_SEC-st);fflush(stdout);}mpz_clears(N,L,S,P,f,NULL);return 0;}
