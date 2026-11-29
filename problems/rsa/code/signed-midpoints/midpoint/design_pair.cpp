// Construct labeled pairs of semiprimes for a bit-sensitivity test.
// Input is an explicitly disclosed pool of candidate primes, never target moduli.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Integer = mpz_class;
using Clock = std::chrono::steady_clock;

static std::vector<unsigned long> sieve_products() {
    std::vector<unsigned long> block;
    unsigned long current = 1;
    for (unsigned int p = 3; p <= 601; p += 2) {
        bool prime = true;
        for (unsigned int q = 3; q*q <= p; q += 2) {
            if (p%q == 0) {prime=false; break;}
        }
        if (!prime) continue;
        if (current > (1UL << 62) / p) {
            block.push_back(current);
            current = 1;
        }
        current *= p;
    }
    block.push_back(current);
    return block;
}

static bool survive_pair(const Integer& x, const Integer& y,
                         const std::vector<unsigned long>& wheel) {
    for (auto m : wheel) {
        if (std::gcd(mpz_fdiv_ui(x.get_mpz_t(),m),m)!=1 ||
            std::gcd(mpz_fdiv_ui(y.get_mpz_t(),m),m)!=1) return false;
    }
    return true;
}

static Integer cut(const Integer& n, const Integer& upper) {
    Integer root;
    mpz_sqrt(root.get_mpz_t(),n.get_mpz_t());
    return (root+1+upper)/2;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const int bit = std::stoi(argv[1]);
    const std::string output = argv[2];
    const int offset = std::stoi(argv[3]);
    const Integer unit = Integer(1)<<1024, upper = unit-1;
    const Integer half = unit/2, full = Integer(1)<<2047;
    const Integer gap = Integer(1)<<bit;
    std::vector<Integer> lefts, rights;
    for (Integer p; std::cin >> p;) {
        if (1000*p>=729*unit && 1000*p<=933*unit) lefts.push_back(p);
        if (1000*p>=855*unit && p<unit) rights.push_back(p);
    }
    if (lefts.empty() || rights.empty()) return 2;
    std::rotate(lefts.begin(),lefts.begin()+(offset%lefts.size()),lefts.end());
    std::rotate(rights.begin(),rights.begin()+((offset*3)%rights.size()),rights.end());
    const auto wheel=sieve_products();
    uint64_t pairs = 0, eligible = 0, tested = 0;
    const auto start = Clock::now();
    for (const auto& b : rights) {
        // One inversion for all candidate primes a below b (batch inversion).
        std::vector<Integer> pref(lefts.size()+1),inv(lefts.size());
        pref[0]=1;
        for (size_t i=0;i<lefts.size();++i) {
            if (lefts[i]==b) pref[i+1]=pref[i];
            else pref[i+1]=(pref[i]*lefts[i])%b;
        }
        Integer running;
        if (!mpz_invert(running.get_mpz_t(),pref.back().get_mpz_t(),b.get_mpz_t())) return 3;
        for(size_t j=lefts.size();j-- > 0;) {
            if(lefts[j]==b)continue;
            inv[j]=(pref[j]*running)%b;
            running=(running*lefts[j])%b;
        }
        const Integer gapmod=gap%b;
        for(size_t i=0;i<lefts.size();++i) {
            const Integer& a=lefts[i];
            if(a>=b)continue;
            ++pairs;
            const Integer x0=(gapmod*inv[i])%b;
            for(int dir : {-1,1}) {
                // a*x - b*y = dir*gap.
                Integer x = dir==1 ? x0 : b-x0;
                if(x<half || x>=a || mpz_even_p(x.get_mpz_t()))continue;
                Integer n=a*x, other=dir==1 ? Integer(n-gap) : Integer(n+gap);
                if(n<full || other<full || n>=unit*unit || other>=unit*unit)continue;
                const Integer& lower=dir==1?other:n;
                if(mpz_tstbit(lower.get_mpz_t(),bit))continue;
                Integer y;
                mpz_divexact(y.get_mpz_t(),other.get_mpz_t(),b.get_mpz_t());
                if(y<half || y>=b || x==b || y==a || x==y)continue;
                if(!survive_pair(x,y,wheel))continue;
                ++eligible;
                Integer t=cut(n,upper),v=cut(other,upper);
                if(!(a<t && b>v))continue;
                if(bit<=1024 && t!=v)continue;
                ++tested;
                if(mpz_probab_prime_p(x.get_mpz_t(),20)==0 || mpz_probab_prime_p(y.get_mpz_t(),20)==0)continue;
                if((n^other)!=gap || a*x!=n || b*y!=other)return 4;
                const double elapsed=std::chrono::duration<double>(Clock::now()-start).count();
                std::ofstream f(output);
                f<<"{\n  \"bit\": "<<bit<<",\n  \"attempted_pairs\": "<<pairs
                 <<",\n  \"post_sieve_candidates\": "<<eligible<<",\n  \"primality_tested_pairs\": "<<tested
                 <<",\n  \"search_seconds\": "<<elapsed<<",\n";
                f<<"  \"left\": {\"N\": \""<<n<<"\", \"p\": \""<<a<<"\", \"q\": \""<<x<<"\", \"t\": \""<<t<<"\"},\n";
                f<<"  \"right\": {\"N\": \""<<other<<"\", \"p\": \""<<b<<"\", \"q\": \""<<y<<"\", \"t\": \""<<v<<"\"}\n}\n";
                std::cout<<"bit "<<bit<<" differing alone; opposite branches; "<<pairs<<" designed pairs; "<<elapsed<<" s\n";
                return 0;
            }
        }
    }
    std::cout<<"No witness at bit "<<bit<<" after "<<pairs<<" pool pairs.\n";
    return 1;
}
