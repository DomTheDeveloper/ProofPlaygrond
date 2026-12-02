// Independent exact check. c++ -O3 -std=c++17 independent.cpp && ./a.out
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using Z = std::int64_t;
constexpr Z bound = 15742220288LL, target = 7678441;
std::vector<Z> primes;

Z sigma(Z x) {
    Z s = 1;
    for (Z p : primes) {
        if (p*p > x) break;
        Z power = 1;
        while (x%p == 0) { x /= p; power *= p; }
        s *= (power*p-1)/(p-1);
    }
    return s*(x == 1 ? 1 : x+1);
}
Z step(Z x) { return 4*x+1-sigma(2*x); }

Z inverse(Z a, Z p) {
    Z x=1, y=0, b=p;
    while (b) {
        Z q=a/b;
        Z rem=a%b, coeff=x-q*y;
        a=b; b=rem; x=y; y=coeff;
    }
    if (a!=1) std::abort();
    return (x%p+p)%p;
}

// For a fixed 2-part u the equation forces m = target-1 (mod 4u-1).
// Factor every odd m in that progression by a segmented sieve.
void inverse_sieve(Z u, std::vector<Z>& hits) {
    Z h=4*u-1, limit=bound/u;
    if (limit < target-1 || std::gcd(target-1,h)>1) return;
    Z first=target-1+h; // target-1 is even; this is the first possible odd m >= target-1.
    const Z stride=2*h, block=65536;
    for (Z base=first; base<=limit; base+=block*stride) {
        Z size=std::min(block, (limit-base)/stride+1);
        std::vector<Z> rem(size), sums(size,1);
        for (Z i=0;i<size;i++) rem[i]=base+i*stride;
        for (Z p : primes) {
            if (p*p>limit) break;
            if (stride%p==0) continue; // gcd(base,stride)=1
            Z index=((p-base%p)%p)*inverse(stride%p,p)%p;
            for (Z i=index;i<size;i+=p) {
                Z factor=1;
                while (rem[i]%p==0) { rem[i]/=p; factor=factor*p+1; }
                sums[i]*=factor;
            }
        }
        for (Z i=0;i<size;i++) {
            Z m=base+stride*i, s=sums[i]*(rem[i]==1 ? 1 : rem[i]+1);
            if (4*u*m+1-h*s==target) hits.push_back(u*m);
        }
    }
}

int main() {
    // Small-prime list by trial division, independent of the Python sieve.
    for (Z k=2;k*k<=2*bound;k++) {
        bool prime=true;
        for (Z p : primes) {
            if (p*p>k) break;
            if (k%p==0) { prime=false; break; }
        }
        if (prime) primes.push_back(k);
    }
    Z count=0;
    std::vector<std::tuple<Z,int,Z>> actual;
    for (Z multiplier : {1,2}) for (Z k=1;multiplier*k*k<=bound;k++) {
        Z n=multiplier*k*k, x=n;
        ++count;
        int t=0;
        while (x>2) { x=step(x); ++t; }
        if (t>=6) actual.emplace_back(n,t,std::max<Z>(x,0));
    }
    std::sort(actual.begin(),actual.end());
    const std::vector<std::tuple<Z,int,Z>> expected{
        {1682,7,1},{727609,6,0},{7678441,7,0},{2946662912LL,6,0}};
    if (count!=214187 || actual!=expected) return 1;
    std::vector<Z> hits;
    for (Z u=1;u<=bound;u*=2) inverse_sieve(u,hits);
    if (hits!=std::vector<Z>{bound}) return 2;
    std::vector<Z> orbit{bound};
    while (orbit.back()>2) orbit.push_back(step(orbit.back()));
    if (orbit!=std::vector<Z>{bound,target,6092672,47089,18554,9271,8669,8667,-4535})
        return 3;
    std::cout << count << " squares and twice-squares; unique inverse " << hits[0]
              << "; signed terminal " << orbit.back() << '\n';
}
