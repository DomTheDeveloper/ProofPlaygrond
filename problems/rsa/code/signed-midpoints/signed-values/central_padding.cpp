// Count the initial primes 3 mod 4 sufficient to give gain >=2^1540 at s=1/2.
// All stop decisions use directed integer bounds, including the log(2) majorant.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using u64=std::uint64_t;

int main() {
    const int maxp=600000000, segment=1<<19;
    const int root=static_cast<int>(std::sqrt(maxp))+1;
    std::vector<bool> base(root+1,true);
    std::vector<int> primes;
    for(int p=2;p<=root;++p) if(base[p]) {
        primes.push_back(p);
        if(p<=root/p)for(int j=p*p;j<=root;j+=p)base[j]=false;
    }
    const u64 unit=u64(1)<<32;
    // log(2)<693148/1000000, by its atanh expansion.
    const u64 goal=(1540ULL*693148*unit+999999)/1000000;
    u64 lo=0,hi=0,count=0;
    long double sum_log2=0;
    for(int start=0;start<maxp;start+=segment) {
        const int end=std::min(start+segment,maxp);
        std::vector<unsigned char> flag(end-start,1);
        for(int p:primes) {
            if(p>(end-1)/p) break;
            int begin=std::max(p*p, ((start+p-1)/p)*p);
            for(int j=begin;j<end;j+=p)flag[j-start]=0;
        }
        for(int p=start+3;p<end;p+=4) {
            if(!flag[p-start]) continue;
            unsigned int a=static_cast<unsigned int>(std::sqrt(p));
            while((a+1ULL)*(a+1)<=static_cast<unsigned int>(p))++a;
            while(a*static_cast<u64>(a)>static_cast<unsigned int>(p))--a;
            // log(1+1/sqrt(p)) >= 1/(a+1)-1/(2p), <= 1/a.
            lo+=unit/(a+1)-(unit+2ULL*p-1)/(2ULL*p);
            hi+=(unit+a-1)/a;
            ++count;sum_log2+=std::log2(static_cast<long double>(p));
            if(lo>=goal) {
                std::cout<<"{\"primes\":"<<count<<",\"last_prime\":"<<p
                         <<",\"lower_ln_ticks\":"<<lo<<",\"upper_ln_ticks\":"<<hi
                         <<",\"scale\":"<<unit<<",\"target_gain_bits\":1540"
                         <<",\"estimated_padding_bits\":"<<static_cast<u64>(sum_log2+1)<<"}\n";
                return 0;
            }
        }
    }
    return 2;
}
