/* Direct bounded evaluation of R_N(1) for an odd distinct-prime semiprime.
 * Norm-one torus with Jacobi -1 parameter; exact signed-gap BSGS.
 * Classical group-order search; not a new general factoring exponent. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <limits.h>
typedef struct {mpz_t x,y;} point;
static mpz_t N,A,tmp0,tmp1,tmp2,tmp3;
static unsigned long long ops;
static void init(point *p){mpz_inits(p->x,p->y,NULL);}
static void clear(point *p){mpz_clears(p->x,p->y,NULL);}
static void set(point *p,const point *q){mpz_set(p->x,q->x);mpz_set(p->y,q->y);}
static void one(point *p){mpz_set_ui(p->x,1);mpz_set_ui(p->y,0);}
static void mul(point *z,const point *p,const point *q){
 mpz_mul(tmp0,p->x,q->x);mpz_mul(tmp1,p->y,q->y);mpz_addmul(tmp0,A,tmp1);
 mpz_mul(tmp2,p->x,q->y);mpz_addmul(tmp2,p->y,q->x);
 mpz_mod(tmp0,tmp0,N);mpz_mod(tmp2,tmp2,N);mpz_set(z->x,tmp0);mpz_set(z->y,tmp2);ops++;
}
static void inv(point *z,const point *p){mpz_set(z->x,p->x);mpz_neg(z->y,p->y);mpz_mod(z->y,z->y,N);}
static void power(point *z,const point *p,const mpz_t e){point b,r;init(&b);init(&r);if(mpz_sgn(e)<0)inv(&b,p);else set(&b,p);one(&r);mpz_t k;mpz_init(k);mpz_abs(k,e);while(mpz_sgn(k)){if(mpz_odd_p(k))mul(&r,&r,&b);mpz_fdiv_q_2exp(k,k,1);if(mpz_sgn(k))mul(&b,&b,&b);}set(z,&r);mpz_clear(k);clear(&b);clear(&r);}
static int proper(const mpz_t p){return mpz_cmp_ui(p,1)>0&&mpz_cmp(p,N)<0&&mpz_divisible_p(N,p);}
static void print_factor(const mpz_t p){mpz_t q,r;mpz_inits(q,r,NULL);if(!proper(p))abort();mpz_divexact(q,N,p);mpz_sub_ui(r,p,1);mpz_sub_ui(q,q,1);mpz_mul(r,r,q);mpz_add_ui(q,q,1);gmp_printf("FOUND p=%Zd q=%Zd R=%Zd\n",p,q,r);mpz_clears(q,r,NULL);}
/* setup return: 0 valid point; 1 factor found; -1 bounded setup failure. */
static int setup(point *g,unsigned long seed){mpz_t t,d,h;mpz_inits(t,d,h,NULL);int status=-1;for(unsigned long a=2;a<100000;a++){mpz_set_ui(A,a);mpz_gcd(h,A,N);if(proper(h)){print_factor(h);status=1;goto end;}if(mpz_jacobi(A,N)==-1){status=0;break;}}
 if(status)goto end;
 status=-1;for(unsigned long k=0;k<256;k++){mpz_set_ui(t,seed+k);mpz_mul(d,t,t);mpz_mul(d,d,A);mpz_ui_sub(d,1,d);mpz_mod(d,d,N);mpz_gcd(h,d,N);if(proper(h)){print_factor(h);status=1;goto end;}if(!mpz_invert(h,d,N))continue;mpz_mul(g->x,t,t);mpz_mul(g->x,g->x,A);mpz_add_ui(g->x,g->x,1);mpz_mul(g->x,g->x,h);mpz_mod(g->x,g->x,N);mpz_mul_ui(g->y,t,2);mpz_mul(g->y,g->y,h);mpz_mod(g->y,g->y,N);if(mpz_sgn(g->y)){status=0;break;}}
 if(!status){mpz_mul(t,g->x,g->x);mpz_mul(d,g->y,g->y);mpz_submul(t,A,d);mpz_mod(t,t,N);if(mpz_cmp_ui(t,1))abort();}
 end:mpz_clears(t,d,h,NULL);return status;}
static int decode(const mpz_t gap){mpz_t s,p,v;mpz_inits(s,p,v,NULL);mpz_mul(v,gap,gap);mpz_addmul_ui(v,N,4);int result=0;if(mpz_perfect_square_p(v)){mpz_sqrt(s,v);mpz_add(p,s,gap);if(mpz_even_p(p)){mpz_fdiv_q_2exp(p,p,1);if(proper(p)){print_factor(p);result=1;}}}mpz_clears(s,p,v,NULL);return result;}
static int cmp(const point *p,const point *q){int c=mpz_cmp(p->x,q->x);return c?c:mpz_cmp(p->y,q->y);}
/* Stable bottom-up mergesort of exponent indices, retaining every duplicate. */
static void sort_index(size_t *idx,size_t *buf,const point *tab,size_t m){
 for(size_t w=1;w<m;w*=2){for(size_t lo=0;lo<m;lo+=2*w){size_t mi=lo+w<m?lo+w:m,hi=lo+2*w<m?lo+2*w:m,i=lo,j=mi;for(size_t k=lo;k<hi;k++)buf[k]=(j==hi||(i<mi&&cmp(&tab[idx[i]],&tab[idx[j]])<=0))?idx[i++]:idx[j++];}memcpy(idx,buf,m*sizeof(*idx));}
}
/* Store every baby exponent, sort by full residue pair, binary-search equal range. */
static int search(const point *g,const mpz_t L,unsigned long W){
 unsigned long m=1;while(m<W/m||(W%m&&m==W/m))m++; /* ceil sqrt; W capped */
 point *tab=malloc(m*sizeof(*tab));size_t *idx=malloc(m*sizeof(*idx)),*buf=malloc(m*sizeof(*buf));if(!tab||!idx||!buf)abort();
 point cur,step,target;init(&cur);init(&step);init(&target);mpz_t e,gap;mpz_inits(e,gap,NULL);one(&cur);
 for(unsigned long j=0;j<m;j++){init(&tab[j]);set(&tab[j],&cur);idx[j]=j;mul(&cur,&cur,g);}
 sort_index(idx,buf,tab,m);
 inv(&step,&cur);mpz_sub_ui(e,N,1);mpz_add(e,e,L);mpz_neg(e,e);power(&target,g,e);
 unsigned long long hits=0;int status=0;unsigned long giant=(W-1)/m+1;
 for(unsigned long i=0;i<giant&&!status;i++){size_t lo=0,hi=m;while(lo<hi){size_t mid=lo+(hi-lo)/2;if(cmp(&tab[idx[mid]],&target)<0)lo=mid+1;else hi=mid;}for(size_t k=lo;k<m&&cmp(&tab[idx[k]],&target)==0;k++){unsigned long j=(unsigned long)idx[k];unsigned long off=i*m+j;if(off>=W)continue;hits++;mpz_add_ui(gap,L,off);if(decode(gap)){status=1;break;}if(hits>=1000000){status=-1;break;}}
  if(!status&&i+1<giant)mul(&target,&target,&step);}
 printf("SEARCH %s width=%lu baby=%lu giant=%lu hits=%llu group_ops=%llu\n",status==1?"FOUND":status==0?"EMPTY":"LIMIT",W,m,giant,hits,ops);
 for(unsigned long j=0;j<m;j++){clear(&tab[j]);}free(tab);free(idx);free(buf);clear(&cur);clear(&step);clear(&target);mpz_clears(e,gap,NULL);return status;
}
int main(int argc,char **argv){if(argc!=5){fprintf(stderr,"usage: torus N signed_gap_L width seed\n");return 2;}mpz_inits(N,A,tmp0,tmp1,tmp2,tmp3,NULL);mpz_t L;mpz_init(L);if(mpz_set_str(N,argv[1],10)||mpz_set_str(L,argv[2],10)||mpz_even_p(N)||mpz_cmp_ui(N,3)<0)return 2;unsigned long W=strtoul(argv[3],NULL,10),seed=strtoul(argv[4],NULL,10);if(!W||W>UINT64_C(68719476736))return 2;point g;init(&g);clock_t t=clock();int status=setup(&g,seed);if(!status){gmp_printf("PARAM a=%Zd\n",A);status=search(&g,L,W);}else if(status<0)puts("SETUP_LIMIT");printf("cpu_seconds=%.9f\n",(double)(clock()-t)/CLOCKS_PER_SEC);clear(&g);mpz_clears(N,A,tmp0,tmp1,tmp2,tmp3,L,NULL);return status<0?3:0;}
