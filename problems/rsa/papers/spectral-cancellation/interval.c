/* Public-interval nonunit detector via consecutive-product interpolation.
 * Classical baby-step/giant-step principle. Odd modulus; power-of-two block.
 * GMP Kronecker substitution for exact convolution, no precomputed factors. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <string.h>
static mpz_t N,F;
static unsigned long mulcalls, shifts;
static mpz_t *vec(size_t n){mpz_t *a=malloc(n*sizeof(mpz_t));if(!a)abort();for(size_t i=0;i<n;i++)mpz_init(a[i]);return a;}
static void del(mpz_t *a,size_t n){for(size_t i=0;i<n;i++)mpz_clear(a[i]);free(a);}
static void mul(mpz_t z,const mpz_t a,const mpz_t b){mpz_mul(z,a,b);mpz_mod(z,z,N);mulcalls++;}
static int proper(const mpz_t x){mpz_gcd(F,x,N);return mpz_cmp_ui(F,1)>0&&mpz_cmp(F,N)<0;}
/* Batch inversion: if product is not a unit, locate proper gcd or return LIMIT. */
static int inverses(mpz_t *out,mpz_t *a,size_t n){mpz_t *p=vec(n+1);mpz_t z;mpz_init(z);mpz_set_ui(p[0],1);for(size_t i=0;i<n;i++)mul(p[i+1],p[i],a[i]);int status=0;
 if(!mpz_invert(z,p[n],N)){status=-1;for(size_t i=0;i<n;i++)if(proper(a[i])){status=1;break;}}
 else for(size_t i=n;i-->0;){mul(out[i],z,p[i]);mul(z,z,a[i]);}
 mpz_clear(z);del(p,n+1);return status;}
/* Inputs canonical mod N. Pad each coefficient so no carry crosses a slot. */
static void conv(mpz_t *out,mpz_t *a,size_t na,mpz_t *b,size_t nb){
 size_t bits=2*mpz_sizeinbase(N,2)+8*sizeof(size_t);size_t slot=(bits+7)/8, nc=na+nb-1;
 unsigned char *A=calloc(na,slot),*B=calloc(nb,slot),*C=calloc(nc,slot);if(!A||!B||!C)abort();
 for(size_t i=0;i<na;i++)mpz_export(A+i*slot,NULL,-1,1,0,0,a[i]);
 for(size_t i=0;i<nb;i++)mpz_export(B+i*slot,NULL,-1,1,0,0,b[i]);
 mpz_t x,y;mpz_inits(x,y,NULL);mpz_import(x,na*slot,-1,1,0,0,A);mpz_import(y,nb*slot,-1,1,0,0,B);mpz_mul(x,x,y);mpz_export(C,NULL,-1,1,0,0,x);
 for(size_t i=0;i<nc;i++){mpz_import(out[i],slot,-1,1,0,0,C+i*slot);mpz_mod(out[i],out[i],N);}
 mpz_clears(x,y,NULL);free(A);free(B);free(C);
}
/* Given f(0),...,f(d), get f(t),...,f(t+k-1) via Lagrange convolution.
 * Every denominator checked by batch inversion. t canonical residue. */
static int shift(mpz_t *out,mpz_t *f,size_t d,const mpz_t t,size_t k){
 shifts++;size_t nu=k+d;mpz_t *u=vec(nu),*iv=vec(nu),*fac=vec(d+1),*fi=vec(d+1),*w=vec(d+1),*v=vec(k+2*d);mpz_t z,h;mpz_inits(z,h,NULL);
 mpz_set_ui(fac[0],1);for(size_t i=1;i<=d;i++){mpz_mul_ui(fac[i],fac[i-1],i);mpz_mod(fac[i],fac[i],N);}
 int status=0;if(!mpz_invert(fi[d],fac[d],N)){status=-1;for(size_t i=2;i<=d;i++){mpz_set_ui(z,i);if(proper(z)){status=1;break;}}goto done;}
 for(size_t i=d;i>0;i--){mpz_mul_ui(fi[i-1],fi[i],i);mpz_mod(fi[i-1],fi[i-1],N);}
 for(size_t i=0;i<=d;i++){mul(w[i],f[i],fi[i]);mul(w[i],w[i],fi[d-i]);if((d-i)&1){mpz_neg(w[i],w[i]);mpz_mod(w[i],w[i],N);}}
 mpz_sub_ui(z,t,d);for(size_t i=0;i<nu;i++){mpz_mod(u[i],z,N);mpz_add_ui(z,z,1);}status=inverses(iv,u,nu);if(status)goto done;
 conv(v,w,d+1,iv,nu);mpz_set_ui(h,1);for(size_t i=0;i<=d;i++)mul(h,h,u[i]);
 for(size_t j=0;j<k;j++){mul(out[j],h,v[j+d]);if(j+1<k){mul(h,h,iv[j]);mul(h,h,u[j+d+1]);}}
 done: mpz_clears(z,h,NULL);del(u,nu);del(iv,nu);del(fac,d+1);del(fi,d+1);del(w,d+1);del(v,k+2*d);return status;
}
/* f_d(i)=product_{j=0}^{d-1}(L+m*i+j), for i=0,...,d. */
static int blocks(mpz_t **result,const mpz_t L,size_t m){
 mpz_t t,im,z;mpz_inits(t,im,z,NULL);mpz_set_ui(z,m);if(!mpz_invert(im,z,N)){int s=proper(z)?1:-1;mpz_clears(t,im,z,NULL);return s;}
 mpz_t *f=vec(2);mpz_mod(f[0],L,N);mpz_add_ui(f[1],L,m);mpz_mod(f[1],f[1],N);int status=0;size_t d=1;
 while(d<m){mpz_t *g=vec(2*d+1),*h=vec(2*d+1);for(size_t i=0;i<=d;i++)mpz_set(g[i],f[i]);mpz_set_ui(t,d+1);status=shift(g+d+1,f,d,t,d);if(!status){mpz_mul_ui(t,im,d);mpz_mod(t,t,N);status=shift(h,f,d,t,2*d+1);}if(!status)for(size_t i=0;i<=2*d;i++)mul(g[i],g[i],h[i]);del(h,2*d+1);del(f,d+1);f=g;d*=2;if(status)break;}
 mpz_clears(t,im,z,NULL);if(status){del(f,d+1);return status;}*result=f;return 0;
}
static int direct_range(const mpz_t L,unsigned long count){mpz_t x;mpz_init_set(x,L);int s=0;for(unsigned long i=0;i<count;i++){if(proper(x)){s=1;break;}mpz_add_ui(x,x,1);}mpz_clear(x);return s;}
static int fast(const mpz_t L,size_t m,int check){mpz_t *f=NULL;int s=blocks(&f,L,m);if(s)return s;mpz_t p,x,z;mpz_inits(p,x,z,NULL);
 for(size_t i=0;i<m;i++){
  if(check){mpz_set_ui(p,1);mpz_add_ui(x,L,i*m);for(size_t j=0;j<m;j++){mul(p,p,x);mpz_add_ui(x,x,1);}if(mpz_cmp(p,f[i])){fprintf(stderr,"block mismatch %zu\n",i);abort();}}
  if(proper(f[i])){s=1;break;}if(mpz_cmp(F,N)==0){mpz_add_ui(z,L,i*m);s=direct_range(z,m);if(!s){/* N itself is a nonunit but no proper divisor returned. */s=-1;}break;}}
 del(f,m+1);mpz_clears(p,x,z,NULL);return s;}
static int direct(const mpz_t L,size_t m){mpz_t x,p;mpz_inits(x,p,NULL);mpz_set(x,L);int s=0;for(size_t i=0;i<m;i++){mpz_set_ui(p,1);for(size_t j=0;j<m;j++){mul(p,p,x);mpz_add_ui(x,x,1);}if(proper(p)){s=1;break;}if(mpz_cmp(F,N)==0){mpz_sub_ui(x,x,m);s=direct_range(x,m);if(!s)s=-1;break;}}mpz_clears(x,p,NULL);return s;}
/* Reusable base polynomial samples. For a query L, shift by (L-1)/m. */
static int reuse(size_t m,int argc,char **argv,int check){
 mpz_t base,im,z,t,L,x,p;mpz_inits(base,im,z,t,L,x,p,NULL);mpz_set_ui(base,1);mpz_t *f=NULL;clock_t start=clock();int s=blocks(&f,base,m);mpz_set_ui(z,m);if(!s&&!mpz_invert(im,z,N))s=proper(z)?1:-1;
 if(s){if(s==1)gmp_printf("SETUP_FOUND %Zd\n",F);else puts("SETUP_LIMIT");goto end;}
 printf("SETUP %.9f %lu %lu\n",(double)(clock()-start)/CLOCKS_PER_SEC,mulcalls,shifts);fflush(stdout);
 for(int j=0;j<argc;j++){
  mpz_set_str(L,argv[j],10);if(mpz_cmp_ui(L,1)<0)abort();mpz_sub_ui(t,L,1);mul(t,t,im);mpz_t *g=vec(m);start=clock();mulcalls=shifts=0;s=shift(g,f,m,t,m);
  if(!s)for(size_t i=0;i<m;i++){
   if(check){mpz_set_ui(p,1);mpz_add_ui(x,L,i*m);for(size_t k=0;k<m;k++){mul(p,p,x);mpz_add_ui(x,x,1);}if(mpz_cmp(p,g[i]))abort();}
   if(proper(g[i])){s=1;break;}if(mpz_cmp(F,N)==0){mpz_add_ui(z,L,i*m);s=direct_range(z,m);if(!s)s=-1;break;}}
  if(s==1){if(mpz_cmp_ui(F,1)<=0||mpz_cmp(F,N)>=0||!mpz_divisible_p(N,F))abort();gmp_printf("FOUND %Zd ",F);}else printf("%s 0 ",s==0?"EMPTY":"LIMIT");
  printf("%zu %.9f %lu %lu\n",m*m,(double)(clock()-start)/CLOCKS_PER_SEC,mulcalls,shifts);fflush(stdout);del(g,m);if(s==1)break;
 }
 end: if(f)del(f,m+1);mpz_clears(base,im,z,t,L,x,p,NULL);return 0;
}
int main(int argc,char **argv){if(argc>=5&&(!strcmp(argv[2],"reuse")||!strcmp(argv[2],"reusecheck"))){mpz_init_set_str(N,argv[1],10);mpz_init(F);size_t m=strtoul(argv[3],NULL,10);if(!m||m>65536||(m&(m-1))||mpz_even_p(N)||mpz_cmp_ui(N,3)<0)return 2;int ret=reuse(m,argc-4,argv+4,!strcmp(argv[2],"reusecheck"));mpz_clears(N,F,NULL);return ret;}if(argc!=5){fprintf(stderr,"usage: interval N L m fast|direct|check\n");return 2;}mpz_init_set_str(N,argv[1],10);mpz_init(F);mpz_t L;mpz_init_set_str(L,argv[2],10);size_t m=strtoul(argv[3],NULL,10);if(!m||m>65536||(m&(m-1))||mpz_even_p(N)||mpz_cmp_ui(N,3)<0||mpz_cmp_ui(L,1)<0)return 2;clock_t t=clock();int s=!strcmp(argv[4],"direct")?direct(L,m):fast(L,m,!strcmp(argv[4],"check"));double sec=(double)(clock()-t)/CLOCKS_PER_SEC;if(s==1){if(mpz_cmp_ui(F,1)<=0||mpz_cmp(F,N)>=0||!mpz_divisible_p(N,F))abort();gmp_printf("FOUND %Zd ",F);}else printf("%s 0 ",s==0?"EMPTY":"LIMIT");printf("%zu %.9f %lu %lu\n",m*m,sec,mulcalls,shifts);mpz_clears(L,N,F,NULL);return 0;}
