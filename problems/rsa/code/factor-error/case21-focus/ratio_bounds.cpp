// Exact weighted square tests at every reduced ratio in the fixed Farey search.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using Z = mpz_class;
constexpr int period=1680, levels=16;
using JumpTable = std::vector<std::array<unsigned short,period>>;

JumpTable make_wheel(unsigned nmod) {
    std::array<bool,period> square{};
    for (int i=0;i<period;++i) square[i*i%period]=true;
    JumpTable jump(period);
    for (int c=0;c<period;++c) {
        int next=4*period;
        unsigned target=4UL*c*nmod%period;
        for (int s=2*period-1;s>=0;--s) {
            int x=s%period;
            if ((s%2)==(1-c%2) && square[(x*x+period-target)%period]) next=s;
            if (s<period) jump[c][s]=next-s;
        }
    }
    return jump;
}
Z isqrt(const Z& x) {Z r; mpz_sqrt(r.get_mpz_t(),x.get_mpz_t());return r;}
Z odd_count(const Z& lo,const Z& hi) {if(hi<lo) return 0;return (hi+1)/2-lo/2;}

struct Stats {
    unsigned long slopes=0, squares=0;
    Z total=0, lower=0, least_gap=0;
    int numerator=0, denominator=1;
};

int main(int argc,char** argv) {
    int bound=argc==2?std::stoi(argv[1]):8192;
    if (bound<2 || bound>32768) return 2;
    Z n; if (!(std::cin>>n) || n<=3 || n%2!=1) return 2;
    const Z B=Z(1)<<1024, top=B*B;
    const Z lo_domain=(n+B-2)/(B-1), hi_domain=isqrt(n);
    const Z midpoint=isqrt(isqrt(n*n*n/top));
    const JumpTable jump=make_wheel(mpz_fdiv_ui(n.get_mpz_t(),period));
    std::vector<int> max_num(bound+1);
    for (int b=1;b<=bound;++b) {Z v=b*top/n;max_num[b]=v.get_ui();}
    int a=1,b=1, next_a=bound+1,next_b=bound;
    const std::array<int,4> cutoffs{64,256,2048,bound};
    std::array<Stats,4> stats;
    Z previous=hi_domain+1, value, s, disc, limit, radicand, lo, hi, gap, count, lower_count;
    auto clock=std::chrono::steady_clock::now();
    while (a<=max_num[b]) {
        const unsigned long c=(unsigned long)a*b;
        mpz_mul_ui(value.get_mpz_t(),n.get_mpz_t(),4*c);
        s=isqrt(value);
        if (s*s<value) ++s;
        const auto& row=jump[c%period];
        unsigned slot=mpz_fdiv_ui(s.get_mpz_t(),period);
        s+=row[slot]; slot=(slot+row[slot])%period;
        disc=s*s-value;
        unsigned squares=0;
        for (int t=0;t<levels;++t) {
            if (mpz_perfect_square_p(disc.get_mpz_t())) {
                ++squares;Z d=isqrt(disc);
                for (int sign: {-1,1}) {
                    Z numerator=s+sign*d;
                    if (mpz_divisible_ui_p(numerator.get_mpz_t(),2*a)) {
                        Z f=numerator/(2*a);
                        if (f>1 && f<n && mpz_divisible_p(n.get_mpz_t(),f.get_mpz_t())) {
                            std::cout<<"{\"factor\":\""<<f<<"\",\"slope\":["<<a<<","<<b<<"]}\n";
                            return 0;
                        }
                    }
                }
            }
            unsigned step=1+row[(slot+1)%period];
            disc+=step*(2*s+step); s+=step; slot=(slot+step)%period;
        }
        // Strict sublevel a*x + b*N/x < s, evaluated with integer endpoints.
        radicand=disc-1; limit=isqrt(radicand);
        lo=(s-limit+2*a-1)/(2*a); hi=(s+limit)/(2*a);
        if(lo<lo_domain)lo=lo_domain;
        if(hi>hi_domain)hi=hi_domain;
        if (hi>=lo) {
            if (hi>=previous) {std::cerr<<"overlapping intervals\n";return 3;}
            previous=lo;
        }
        count=odd_count(lo,hi);lower_count=odd_count(lo,std::min(hi,midpoint));
        gap=limit+1;
        for (size_t i=0;i<stats.size();++i) if (b<=cutoffs[i]) {
            Stats& st=stats[i]; ++st.slopes;st.squares+=squares;st.total+=count;st.lower+=lower_count;
            if (st.least_gap==0 || gap*st.denominator<st.least_gap*b) {
                st.least_gap=gap;st.numerator=a;st.denominator=b;
            }
        }
        if (next_a*b-a*next_b!=1) return 4;
        int k=(bound+b)/next_b;
        int after_a=k*next_a-a, after_b=k*next_b-b;
        a=next_a;b=next_b;next_a=after_a;next_b=after_b;
    }
    std::cout<<"{\"max_denominator\":"<<bound<<",\"admissible_levels_per_ratio\":"<<levels<<",\"wheel\":"<<period<<",\"by_denominator\":[";
    for(size_t i=0;i<stats.size();++i) {
        if(i) std::cout<<",";
        const Stats& x=stats[i];
        std::cout<<"{\"through\":"<<cutoffs[i]<<",\"slopes\":"<<x.slopes<<",\"square_hits\":"<<x.squares
                 <<",\"odd_positions\":\""<<x.total<<"\",\"odd_at_or_below_midpoint\":\""<<x.lower
                 <<"\",\"min_gap_over_denominator_numerator\":\""<<x.least_gap
                 <<"\",\"slope_at_minimum\":["<<x.numerator<<","<<x.denominator<<"]}";
    }
    std::cout<<"],\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-clock).count()<<"}\n";
}
