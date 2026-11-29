// Reproduce the fixed order certificates for the supplied integer #21.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using Z = mpz_class;

std::vector<int> primes_through(int limit) {
    std::vector<bool> composite(limit / 2 + 1, false);
    for (int p = 3; 1LL*p*p <= limit; p += 2) {
        if (composite[p/2]) continue;
        for (long long v = 1LL*p*p; v <= limit; v += 2*p) composite[v/2] = true;
    }
    std::vector<int> result{2};
    for (int p=3; p<=limit; p+=2) if (!composite[p/2]) result.push_back(p);
    return result;
}

Z all_smooth_exponent(const std::vector<int>& primes, int cutoff) {
    const Z limit = Z(1) << 2048;
    std::vector<Z> powers;
    for (int p : primes) {
        if (p>cutoff) break;
        unsigned low=0, high=2049;
        Z value;
        while (high-low>1) {
            unsigned mid=(low+high)/2;
            mpz_ui_pow_ui(value.get_mpz_t(), p, mid);
            if (value<=limit) low=mid; else high=mid;
        }
        mpz_ui_pow_ui(value.get_mpz_t(), p, low);
        powers.push_back(std::move(value));
    }
    while (powers.size()>1) {
        std::vector<Z> next;
        for (size_t i=0; i<powers.size(); i+=2) {
            if (i+1<powers.size()) powers[i]*=powers[i+1];
            next.push_back(std::move(powers[i]));
        }
        powers=std::move(next);
    }
    return powers.front();
}

Z power(const Z& a,const Z& e,const Z& n) {
    Z r; mpz_powm(r.get_mpz_t(),a.get_mpz_t(),e.get_mpz_t(),n.get_mpz_t()); return r;
}
Z divisor(const Z& a,const Z& n) {
    Z r; mpz_gcd(r.get_mpz_t(),a.get_mpz_t(),n.get_mpz_t()); return r;
}
Z mod(const Z& a, const Z& n) {
    Z r; mpz_mod(r.get_mpz_t(),a.get_mpz_t(),n.get_mpz_t()); return r;
}
struct Quadratic { Z x,y; };
Quadratic multiply(const Quadratic& a,const Quadratic& b,const Z& n) {
    return {mod(a.x*b.x+3*a.y*b.y,n),mod(a.x*b.y+a.y*b.x,n)};
}
Quadratic small_power(Quadratic point,unsigned exponent,const Z& n) {
    Quadratic result{1,0};
    while(exponent) {
        if(exponent&1) result=multiply(result,point,n);
        exponent>>=1;
        if (exponent) point=multiply(point,point,n);
    }
    return result;
}
std::pair<Z,Z> lucas_traces(const Z& e,const Z& n) {
    Z low=2,high=4;
    for (size_t i=mpz_sizeinbase(e.get_mpz_t(),2); i-- > 0;) {
        Z cross=mod(low*high-4,n);
        if (mpz_tstbit(e.get_mpz_t(),i)) {high=mod(high*high-2,n); low=std::move(cross);}
        else {low=mod(low*low-2,n); high=std::move(cross);}
    }
    return {low,high};
}

int main(int argc,char** argv) {
    if (argc != 2 || (std::string(argv[1])!="minus" && std::string(argv[1])!="quadratic")) return 2;
    const bool quadratic=std::string(argv[1])=="quadratic";
    const int cutoff=quadratic?20000:100000;
    const int end=quadratic?2000000:100000000;
    Z n; if (!(std::cin>>n) || n<=3 || n%6!=5) return 2;
    auto start=std::chrono::steady_clock::now();
    auto primes=primes_through(end);
    Z e=all_smooth_exponent(primes,cutoff);
    Z residue, next_trace=0, first_gcd, product=1;
    int used=0, last=0;
    if (!quadratic) {
        residue=power(2,e,n); first_gcd=divisor(residue-1,n);
        std::map<int,Z> gaps;
        Z value=1;
        for (int p : primes) {
            if (p<=cutoff) continue;
            int gap=p-last;
            if (!gaps.count(gap)) gaps.emplace(gap,power(residue,gap,n));
            value=mod(value*gaps.at(gap),n);
            product=mod(product*(value-1),n); last=p; ++used;
        }
        if (value!=power(residue,last,n)) return 3;
    } else {
        auto traces=lucas_traces(e,n);
        residue=traces.first; next_trace=traces.second;
        first_gcd=divisor(residue-2,n);
        Z inverse6; mpz_invert(inverse6.get_mpz_t(),Z(6).get_mpz_t(),n.get_mpz_t());
        Quadratic point{mod(residue*((n+1)/2),n),mod((next_trace-2*residue)*inverse6,n)};
        if (mod(point.x*point.x-3*point.y*point.y,n)!=1) return 4;
        Quadratic value{1,0}; std::map<int,Quadratic> gaps;
        for (int p : primes) {
            if (p<=cutoff) continue;
            int gap=p-last;
            if (!gaps.count(gap)) gaps.emplace(gap,small_power(point,gap,n));
            value=multiply(value,gaps.at(gap),n);
            product=mod(product*(2*value.x-2),n); last=p; ++used;
        }
        auto final=small_power(point,last,n);
        if (value.x!=final.x || value.y!=final.y) return 5;
    }
    Z second_gcd=divisor(product,n);
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"{\"mode\":\""<<argv[1]<<"\",\"cutoff\":"<<cutoff<<",\"single_prime_limit\":"<<end
             <<",\"exponent_bits\":"<<mpz_sizeinbase(e.get_mpz_t(),2)<<",\"stage_two_primes\":"<<used
             <<",\"first_residue\":\""<<residue<<"\",\"successor_trace\":\""<<next_trace
             <<"\",\"product_residue\":\""<<product<<"\",\"gcd_first\":\""<<first_gcd
             <<"\",\"gcd_product\":\""<<second_gcd<<"\",\"seconds\":"<<seconds<<"}\n";
}
