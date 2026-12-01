/* Independent direct loop baseline, C/GMP, same input as polyfloor.c. */
#include <gmp.h>
#include <stdio.h>
int main(void){mpz_t n,D,z,s,c[65];mpz_inits(n,D,z,s,NULL);for(int j=0;j<65;j++)mpz_init(c[j]);unsigned long H;unsigned d;if(gmp_scanf("%Zd %Zd %lu %u",n,D,&H,&d)!=4||d>64||!mpz_fits_ulong_p(n))return 1;for(unsigned j=0;j<=d;j++)if(gmp_scanf("%Zd",c[j])!=1)return 1;mpz_set_ui(s,0);for(unsigned long i=0;i<mpz_get_ui(n);i++){mpz_set(z,c[d]);for(unsigned j=d;j>0;j--){mpz_mul_ui(z,z,i);mpz_add(z,z,c[j-1]);}mpz_fdiv_q(z,z,D);mpz_add(s,s,z);}gmp_printf("%Zd\n",s);for(int j=0;j<65;j++)mpz_clear(c[j]);mpz_clears(n,D,z,s,NULL);return 0;}
