/* Reusable arithmetic-progression product interpolation. LP64 C11/GMP.
 * Header N B Q followed by Q rows L stride. B power of two <=65536.
 * One polynomial preparation for all queries at fixed N,B. */
#define main interval_main
#include "interval.c"
#undef main

/* Build values of F_B(t)=prod_{j<B}(Bt+j), at integer t=0,...,B. */
static Z *prepare(mpz_srcptr N,unsigned long B,mpz_ptr witness){
 Z *v=arr(2);mpz_set_ui(v[0],0);mpz_set_ui(v[1],B);mpz_mod(v[1],v[1],N);
 mpz_t t,inv;mpz_inits(t,inv,NULL);mpz_set_ui(t,B);
 if(!inverse(inv,t,N,witness)){clr(v,2);v=NULL;goto done;}
 for(size_t d=1;d<B;d*=2){Z *a=arr(2*d+1),*b=arr(2*d+1);for(size_t j=0;j<=d;j++)mpz_set(a[j],v[j]);mpz_set_ui(t,d+1);int ok=shift(a+d+1,v,d,t,d,N,witness);
  if(ok){mpz_mul_ui(t,inv,d);mpz_mod(t,t,N);ok=shift(b,v,d,t,2*d+1,N,witness);}
  if(ok)for(size_t j=0;j<=2*d;j++)mm(a[j],a[j],b[j],N);
  clr(b,2*d+1);clr(v,d+1);if(!ok){clr(a,2*d+1);v=NULL;goto done;}v=a;
 }
 done:mpz_clears(t,inv,NULL);return v;
}
static int query(mpz_ptr out,mpz_ptr witness,mpz_srcptr N,Z*v,unsigned long B,mpz_srcptr L,mpz_srcptr S){
 mpz_t t,den,inv,x,scale,g,start;mpz_inits(t,den,inv,x,scale,g,start,NULL);int rc=2;mpz_set_ui(out,0);mpz_set_ui(witness,0);
 mpz_mul_ui(den,S,B);mpz_mod(den,den,N);if(!inverse(inv,den,N,witness)){rc=proper(witness,N)?1:2;goto done;}
 mm(t,L,inv,N);Z *w=arr(B);
 /* Known grid points are copied rather than interpolated through zero denominators. */
 for(size_t i=0;i<B;){mpz_add_ui(x,t,i);mpz_mod(x,x,N);
  if(mpz_cmp_ui(x,B)<=0){mpz_set(w[i++],v[mpz_get_ui(x)]);continue;}
  size_t j=i+1;while(j<B){mpz_add_ui(x,t,j);mpz_mod(x,x,N);if(mpz_cmp_ui(x,B)<=0)break;j++;}
  mpz_add_ui(x,t,i);if(!shift(w+i,v,B,x,j-i,N,witness)){rc=proper(witness,N)?1:2;goto clear;}i=j;
 }
 mpz_powm_ui(scale,S,B,N);mpz_set_ui(out,1);for(size_t i=0;i<B;i++){mm(w[i],w[i],scale,N);mm(out,out,w[i],N);}
 mpz_gcd(g,out,N);if(mpz_cmp_ui(g,1)==0){rc=0;goto clear;}if(proper(g,N)){mpz_set(witness,g);rc=1;goto clear;}
 for(size_t j=0;j<B;j++){mpz_gcd(g,w[j],N);if(proper(g,N)){mpz_set(witness,g);rc=1;break;}if(mpz_cmp(g,N)==0){mpz_mul_ui(start,S,j*B);mpz_add(start,start,L);for(size_t i=0;i<B;i++){mpz_gcd(g,start,N);if(proper(g,N)){mpz_set(witness,g);rc=1;break;}mpz_add(start,start,S);}if(rc==1)break;}}
 clear:clr(w,B);
 done:mpz_clears(t,den,inv,x,scale,g,start,NULL);return rc;
}
int main(void){mpz_t N,L,S,P,f,prep_f;mpz_inits(N,L,S,P,f,prep_f,NULL);unsigned long B,Q;
 while(gmp_scanf("%Zd %lu %lu",N,&B,&Q)==3){if(B<1||B>65536||(B&(B-1))||mpz_cmp_ui(N,2)<0||Q>10000)return 1;
  clock_t st=clock();mpz_set_ui(prep_f,0);Z*v=prepare(N,B,prep_f);gmp_printf("PREP %s %Zd %.9f\n",v?"OK":proper(prep_f,N)?"FOUND":"LIMIT",prep_f,(double)(clock()-st)/CLOCKS_PER_SEC);fflush(stdout);
  for(unsigned long j=0;j<Q;j++){if(gmp_scanf("%Zd %Zd",L,S)!=2)return 1;mpz_set_ui(P,0);mpz_set_ui(f,0);st=clock();int rc=2;
   if(mpz_sgn(L)<=0||mpz_sgn(S)<=0){puts("INVALID");continue;}
   if(v)rc=query(P,f,N,v,B,L,S);else if(proper(prep_f,N)){mpz_set(f,prep_f);rc=1;}
   gmp_printf("%s %Zd %Zd %.9f\n",rc==0?"EMPTY":rc==1?"FOUND":"LIMIT",P,f,(double)(clock()-st)/CLOCKS_PER_SEC);fflush(stdout);
  }if(v)clr(v,B+1);
 }mpz_clears(N,L,S,P,f,prep_f,NULL);return 0;}
