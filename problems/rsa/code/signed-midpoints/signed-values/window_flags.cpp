// Test the coprimality flags needed by the theta sum only where the public
// wide prime brackets allow a hit. Neither prime is passed to this program.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <set>
#include <vector>
using Z=mpz_class;

int main() {
    Z n,cut,a,b;
    if(!(std::cin>>n>>cut>>a>>b) || a<=0 || b<a || b-a>262144 || cut>=n) return 2;
    Z qlo=(n+b-1)/b,qhi=n/a;
    std::vector<std::pair<Z,Z>> boxes{{a,b},{qlo,qhi}};
    std::set<Z> hits;unsigned long tested=0;
    for(const auto& box:boxes) {
        Z start=box.first;
        if(mpz_even_p(start.get_mpz_t())) ++start;
        for(Z j=1; j*start<=cut; j+=2) {
            Z top=cut/j;if(top>box.second)top=box.second;
            for(Z v=start;v<=top;v+=256) {
                Z end=v+254;if(end>top)end=top;
                Z product=1;std::vector<Z> indices;
                for(Z x=v;x<=end;x+=2) {
                    indices.push_back(j*x);
                    product=product*indices.back()%n;
                    ++tested;
                }
                if(mpz_jacobi(product.get_mpz_t(),n.get_mpz_t())==0)
                    for(const Z& e:indices)
                        if(mpz_jacobi(e.get_mpz_t(),n.get_mpz_t())==0)hits.insert(e);
            }
        }
    }
    std::cerr<<tested<<"\n";
    for(const Z& e:hits)std::cout<<e<<"\n";
}
