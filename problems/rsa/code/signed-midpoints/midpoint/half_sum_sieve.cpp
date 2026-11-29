// A bounded test of local square conditions in the specified half-sum intervals.
// Output contains counts of surviving positions and the largest modulus needed.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

static std::vector<unsigned> odd_primes() {
    std::vector<unsigned> result;
    for(unsigned p=5;p<=719;p+=2) {
        bool prime=true;
        for(unsigned d=3;d*d<=p;d+=2) if(p%d==0){prime=false;break;}
        if(prime)result.push_back(p);
    }
    return result;
}
static std::vector<char> table(const mpz_class& n,const mpz_class& h0,unsigned mod) {
    unsigned n0=mpz_fdiv_ui(n.get_mpz_t(),mod),start=mpz_fdiv_ui(h0.get_mpz_t(),mod);
    std::vector<char> square(mod),good(mod);
    for(unsigned x=0;x<mod;++x)square[x*x%mod]=1;
    for(unsigned r=0;r<mod;++r)good[r]=square[((r+start)*(r+start)+mod-n0)%mod];
    return good;
}
int main() {
    const auto ps=odd_primes();
    std::string key;
    mpz_class n,h;
    std::uint64_t count;
    while(std::cin>>key>>n>>h>>count) {
        std::vector<std::uint64_t> offsets;
        auto even=table(n,h,64),three=table(n,h,27);
        std::vector<std::vector<char>> ok;
        std::vector<std::uint64_t> survived(ps.size()+1);
        for(auto p:ps)ok.push_back(table(n,h,p));
        for(unsigned r=0;r<1728;++r) {
            if(!even[r%64] || !three[r%27])continue;
            for(std::uint64_t i=r;i<count;i+=1728) {
                ++survived[0];
                for(size_t j=0;j<ps.size();++j) {
                    if(!ok[j][i%ps[j]])break;
                    ++survived[j+1];
                    if(j+1==ps.size() && offsets.size()<16)offsets.push_back(i);
                }
            }
        }
        auto empty=std::find(survived.begin(),survived.end(),0);
        const unsigned largest=empty==survived.end()?0:empty==survived.begin()?3:ps[(empty-survived.begin())-1];
        std::cout<<key<<" "<<count<<" "<<largest<<" "<<survived[0];
        for(unsigned p:{11,23,47,71,113,179,719}) {
            const auto it=std::find(ps.begin(),ps.end(),p);
            std::cout<<" "<<survived[(it-ps.begin())+1];
        }
        for(auto off:offsets) std::cout<<" "<<off;
        std::cout<<"\n";
    }
}
