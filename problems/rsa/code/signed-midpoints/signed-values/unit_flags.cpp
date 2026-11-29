// Return nonunit positions for a short, stated toy scan. No factor is supplied.
// Batch products speed up empty-block tests. Only the boolean unit predicate is used.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>

using u64 = std::uint64_t;
using u128 = __uint128_t;

int main() {
    u64 n, first, last;
    if (!(std::cin>>n>>first>>last) || n<3 || !(n&1) || n>=(u64(1)<<56)
        || first>last || last>=n) return 2;
    u64 reciprocal=1;
    for (int i=0; i<6; ++i) reciprocal*=2-n*reciprocal;
    reciprocal=-reciprocal;
    const auto reduce=[&](u128 x) {
        const u64 m=static_cast<u64>(x)*reciprocal;
        const u64 y=static_cast<u64>((x+static_cast<u128>(m)*n)>>64);
        return y>=n ? y-n : y;
    };
    // The extra Montgomery scale is a unit, so it preserves every zero test.
    for (u64 a=first|1; a<=last;) {
        const u64 b=std::min(last,a+2*1023);
        u64 product=1;
        for (u64 j=a;j<=b;j+=2) product=reduce(static_cast<u128>(product)*j);
        if (std::gcd(n,product)>1)
            for (u64 j=a;j<=b;j+=2)
                if (std::gcd(n,j)>1) std::cout<<j<<'\n';
        a=(b+1)|1;
    }
}
