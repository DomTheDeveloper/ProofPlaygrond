/* Geometric-grid interpolation for a complete weighted-exponent product.
 * Input N base a b K B step; covers K,K+step,...,K+(B^2-1)*step.
 * B a power of two <=65536, step <=1000000.
 * Unit-denominator failures may expose a proper factor, or return LIMIT.
 * EMPTY certifies that no K in the block can equal a*p+b*q for N=pq, p,q primes.
 * C11/GMP LP64. Includes additive conv and batch inversion helpers. */
#define main interval_main
#include "interval.c"
#undef main

/* f(t^0),...,f(t^d) -> f(z),...,f(z*t^(k-1)). */
static int gshift(Z *out,Z*v,size_t d,mpz_srcptr z,size_t k,mpz_srcptr t,mpz_srcptr N,mpz_ptr witness){
 size_t n=d+k;Z *tp=arr(d+1),*pre=arr(d+1),*delta=arr(d+1),*di=arr(d+1),*w=arr(d+1),*den=arr(n),*iv=arr(n);
 mpz_t it,x,e,f,h,g;mpz_inits(it,x,e,f,h,g,NULL);int ok=0;
 if(!inverse(it,t,N,witness))goto done;
 mpz_set_ui(tp[0],1);mpz_set_ui(pre[0],1);
 for(size_t j=1;j<=d;j++){mm(tp[j],tp[j-1],t,N);mpz_sub_ui(x,tp[j],1);mpz_mod(x,x,N);mm(pre[j],pre[j-1],x,N);}
 /* delta_j=(-1)^(d-j) t^(jd-j(j+1)/2) pre_j pre_(d-j). */
 mpz_set_ui(e,1);for(size_t j=0;j<=d;j++){mm(delta[j],pre[j],pre[d-j],N);mm(delta[j],delta[j],e,N);if((d-j)&1){mpz_neg(delta[j],delta[j]);mpz_mod(delta[j],delta[j],N);}if(j<d)mm(e,e,tp[d-j-1],N);}
 if(!inverses(di,delta,d+1,N,witness)){
  if(!proper(witness,N))for(size_t j=1;j<=d;j++){mpz_sub_ui(x,tp[j],1);mpz_gcd(witness,x,N);if(proper(witness,N))break;}
  goto done;
 }
 mpz_set_ui(e,1);for(size_t j=0;j<=d;j++){mm(w[j],v[j],di[j],N);mm(w[j],w[j],e,N);mm(e,e,it,N);}
 mpz_powm_ui(x,it,d,N);mm(x,x,z,N);for(size_t j=0;j<n;j++){mpz_sub_ui(den[j],x,1);mpz_mod(den[j],den[j],N);mm(x,x,t,N);}
 if(!inverses(iv,den,n,N,witness))goto done;
 conv_slice(out,d,k,w,d+1,iv,n,N);
 mpz_powm_ui(f,t,(unsigned long)d*(d+1)/2,N);for(size_t j=0;j<=d;j++)mm(f,f,den[j],N);
 for(size_t i=0;i<k;i++){mm(out[i],out[i],f,N);if(i+1<k){mm(f,f,den[d+i+1],N);mm(f,f,iv[i],N);}}
 ok=1;
 done:mpz_clears(it,x,e,f,h,g,NULL);clr(tp,d+1);clr(pre,d+1);clr(delta,d+1);clr(di,d+1);clr(w,d+1);clr(den,n);clr(iv,n);return ok;
}
/* A simultaneous collision may be the actual weighted coordinate: decode both roots. */
static int decode_k(mpz_ptr witness,mpz_srcptr N,mpz_srcptr K,unsigned long a,unsigned long b){
 mpz_t d,t,z,den,x;mpz_inits(d,t,z,den,x,NULL);mpz_mul(d,K,K);mpz_mul_ui(t,N,a);mpz_mul_ui(t,t,b);mpz_mul_ui(t,t,4);mpz_sub(d,d,t);int ok=0;
 if(mpz_sgn(d)>=0&&mpz_perfect_square_p(d)){mpz_sqrt(z,d);mpz_set_ui(den,a);mpz_mul_ui(den,den,2);for(int sign=-1;sign<=1;sign+=2){if(sign<0)mpz_sub(x,K,z);else mpz_add(x,K,z);if(mpz_divisible_p(x,den)){mpz_divexact(x,x,den);if(proper(x,N)){mpz_set(witness,x);ok=1;break;}}}}
 mpz_clears(d,t,z,den,x,NULL);return ok;
}
static int geometric(mpz_ptr out,mpz_ptr witness,mpz_srcptr N,mpz_srcptr g,unsigned long a,unsigned long b,mpz_srcptr K,unsigned long B,unsigned long step){
 mpz_t A,E,t,z,x,y,G,h;mpz_inits(A,E,t,z,x,y,G,h,NULL);int rc=2;mpz_set_ui(out,0);mpz_set_ui(witness,0);mpz_gcd(G,g,N);if(mpz_cmp_ui(G,1)!=0){if(proper(G,N)){mpz_set(witness,G);rc=1;}goto done;}
 mpz_mul_ui(E,N,b);mpz_add_ui(E,E,a);mpz_powm(A,g,E,N);mpz_powm_ui(h,g,step,N);mpz_powm_ui(t,h,B,N);
 Z*v=arr(2);mpz_ui_sub(v[0],1,A);mpz_mod(v[0],v[0],N);mpz_sub(v[1],t,A);mpz_mod(v[1],v[1],N);
 for(size_t d=1;d<B;d*=2){Z*u=arr(2*d+1),*w=arr(2*d+1);for(size_t j=0;j<=d;j++)mpz_set(u[j],v[j]);mpz_powm_ui(z,t,d+1,N);int ok=gshift(u+d+1,v,d,z,d,t,N,witness);
  if(ok){mpz_powm_ui(z,h,d,N);ok=gshift(w,v,d,z,2*d+1,t,N,witness);}if(ok)for(size_t j=0;j<=2*d;j++)mm(u[j],u[j],w[j],N);clr(w,2*d+1);clr(v,d+1);if(!ok){clr(u,2*d+1);rc=proper(witness,N)?1:2;goto done;}v=u;
 }
 Z*w=arr(B);mpz_powm(z,g,K,N);int ok=gshift(w,v,B,z,B,t,N,witness);clr(v,B+1);if(!ok){rc=proper(witness,N)?1:2;goto cleanup;}
 mpz_set_ui(out,1);for(size_t j=0;j<B;j++)mm(out,out,w[j],N);mpz_gcd(G,out,N);if(mpz_cmp_ui(G,1)==0){rc=0;goto cleanup;}if(proper(G,N)){mpz_set(witness,G);rc=1;goto cleanup;}
 unsigned long checked=0;for(size_t j=0;j<B;j++){mpz_gcd(G,w[j],N);if(proper(G,N)){mpz_set(witness,G);rc=1;break;}if(mpz_cmp(G,N)==0){mpz_add_ui(E,K,j*B*step);mpz_powm(x,g,E,N);for(size_t i=0;i<B&&checked<4*B;i++,checked++){mpz_sub(y,x,A);mpz_gcd(G,y,N);if(proper(G,N)){mpz_set(witness,G);rc=1;break;}if(mpz_cmp(G,N)==0){mpz_add_ui(E,K,(j*B+i)*step);if(decode_k(witness,N,E,a,b)){rc=1;break;}}mm(x,x,h,N);}if(rc==1||checked>=4*B)break;}}
 cleanup:clr(w,B);
 done:mpz_clears(A,E,t,z,x,y,G,h,NULL);return rc;
}
static int gdirect(mpz_ptr out,mpz_ptr witness,mpz_srcptr N,mpz_srcptr g,unsigned long a,unsigned long b,mpz_srcptr K,unsigned long B,unsigned long step){mpz_t A,E,x,y,G,h;mpz_inits(A,E,x,y,G,h,NULL);mpz_mul_ui(E,N,b);mpz_add_ui(E,E,a);mpz_powm(A,g,E,N);mpz_powm(x,g,K,N);mpz_powm_ui(h,g,step,N);mpz_set_ui(out,1);uint64_t W=(uint64_t)B*B;for(uint64_t j=0;j<W;j++){mpz_sub(y,x,A);mm(out,out,y,N);mm(x,x,h,N);}mpz_gcd(G,out,N);int rc=2;if(mpz_cmp_ui(G,1)==0)rc=0;else if(proper(G,N)){mpz_set(witness,G);rc=1;}else{mpz_powm(x,g,K,N);for(uint64_t j=0;j<W;j++){mpz_sub(y,x,A);mpz_gcd(G,y,N);if(proper(G,N)){mpz_set(witness,G);rc=1;break;}mm(x,x,h,N);}}mpz_clears(A,E,x,y,G,h,NULL);return rc;}
int main(int argc,char**argv){int slow=argc>1&&!strcmp(argv[1],"direct");mpz_t N,g,K,P,f;mpz_inits(N,g,K,P,f,NULL);unsigned long a,b,B,step;while(gmp_scanf("%Zd %Zd %lu %lu %Zd %lu %lu",N,g,&a,&b,K,&B,&step)==7){if(!step||step>1000000||B<1||B>65536||(B&(B-1))||!a||!b||mpz_cmp_ui(N,2)<0||mpz_sgn(g)<=0||mpz_sgn(K)<0){puts("INVALID");continue;}mpz_set_ui(f,0);mpz_set_ui(P,0);clock_t st=clock();int rc=slow?gdirect(P,f,N,g,a,b,K,B,step):geometric(P,f,N,g,a,b,K,B,step);gmp_printf("%s %Zd %Zd %.9f\n",rc==0?"EMPTY":rc==1?"FOUND":"LIMIT",P,f,(double)(clock()-st)/CLOCKS_PER_SEC);fflush(stdout);}mpz_clears(N,g,K,P,f,NULL);return 0;}
