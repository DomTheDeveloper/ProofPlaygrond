#include <gmpxx.h>
#include <iostream>
int main(int argc,char**argv){
  const unsigned long count=std::stoul(argv[1]), width=std::stoul(argv[2]);
  mpz_class n; std::cin>>n; mpz_class rotated,base,delta,step,root,g,v;
  unsigned long squares=0;
  for(unsigned long k=1;k<=count;++k){
    rotated=4*k*n;
    mpz_sqrt(base.get_mpz_t(),rotated.get_mpz_t());
    if(base*base<rotated)base++;
    delta=base*base-rotated;step=2*base+1;
    for(unsigned j=0;j<width;++j){
      if(mpz_perfect_square_p(delta.get_mpz_t())){
        ++squares;mpz_sqrt(root.get_mpz_t(),delta.get_mpz_t());v=base+j+root;
        mpz_gcd(g.get_mpz_t(),v.get_mpz_t(),n.get_mpz_t());
        if(g>1 && g<n){std::cout<<"factor "<<g<<" quotient "<<n/g<<" k "<<k<<" offset "<<j<<std::endl;return 0;}
      }
      delta+=step;step+=2;
    }
  }
  std::cout<<"completed "<<count*width<<" square hits "<<squares<<std::endl;
}
