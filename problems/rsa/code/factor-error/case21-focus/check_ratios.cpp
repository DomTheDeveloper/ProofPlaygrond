// An independent denominator-first enumeration. It enumerates admissible
// residues by period and sends the few survivors of further sieves to sqrtrem.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using Z=mpz_class;
struct Filter {
    unsigned m;
    std::vector<char> square;
    explicit Filter(unsigned modulus):m(modulus),square(m,0) {
        for(unsigned long j=0;j<m;++j)square[j*j%m]=1;
    }
    bool possible(unsigned s, unsigned target) const {
        return square[(static_cast<unsigned long>(s)*s+m-target)%m];
    }
};
Z floor_sqrt(const Z& v) {Z s; mpz_sqrt(s.get_mpz_t(),v.get_mpz_t());return s;}
Z integer_count(const Z& lo,const Z& hi) {
    if (lo>hi) return 0;
    Z first=lo+(mpz_even_p(lo.get_mpz_t())?1:0);
    if(first>hi)return 0;
    return (hi-first)/2+1;
}
int main() {
    Z n; if(!(std::cin>>n))return 2;
    size_t interval_count=0; std::cin>>interval_count;
    std::vector<std::pair<Z,Z>> known(interval_count);
    for(size_t i=0;i<known.size();++i) {
        auto& interval=known[i];
        if(!(std::cin>>interval.first>>interval.second) || interval.first>interval.second) return 5;
        if(i && known[i-1].second>=interval.first) return 5;
    }
    constexpr unsigned Q=8192, wheel=1680, levels=16;
    Z cap=Z(1)<<1024, lower=(n-1)/(cap-1)+1,upper=floor_sqrt(n);
    Z midpoint=floor_sqrt(floor_sqrt(n*n*n/(cap*cap)));
    const std::array<Filter,3> filters{Filter(11*13*17*19),Filter(23*29*31),Filter(37*41*43)};
    std::array<unsigned,3> reduced_n;
    for(unsigned i=0;i<filters.size();++i)reduced_n[i]=mpz_fdiv_ui(n.get_mpz_t(),filters[i].m);
    Filter first_sieve(wheel);
    const unsigned nm=mpz_fdiv_ui(n.get_mpz_t(),wheel);
    std::vector<std::vector<unsigned>> residues(wheel);
    for(unsigned t=0;t<wheel;++t)for(unsigned j=(1-t%2);j<wheel;j+=2) {
        if(first_sieve.possible(j,4UL*t*nm%wheel))residues[t].push_back(j);
    }
    unsigned long slopes=0, roots_checked=0;
    Z total=0,low_half=0,min_gap=0,overlap=0,overlap_low=0;unsigned min_a=0,min_b=1;
    for(unsigned b=1;b<=Q;++b) {
        Z maxa=b*cap*cap/n;
        for(unsigned a=b;a<=maxa.get_ui();++a) {
            if(std::gcd(a,b)!=1U)continue;
            unsigned long c=(unsigned long)a*b;
            Z z=4*c*n;
            Z start=floor_sqrt(z-1)+1;
            unsigned start_mod=mpz_fdiv_ui(start.get_mpz_t(),wheel);
            const auto& classes=residues[c%wheel];
            size_t initial=std::lower_bound(classes.begin(),classes.end(),start_mod)-classes.begin();
            auto delta=[&](size_t j) {j+=initial;return static_cast<unsigned>((j/classes.size())*wheel+classes[j%classes.size()]-start_mod);};
            std::array<unsigned,3> base, target;
            for(unsigned i=0;i<filters.size();++i) {
                base[i]=mpz_fdiv_ui(start.get_mpz_t(),filters[i].m);
                target[i]=4UL*(c%filters[i].m)*reduced_n[i]%filters[i].m;
            }
            for(unsigned j=0;j<levels;++j) {
                auto step=delta(j);bool viable=true;
                for(unsigned i=0;i<filters.size();++i)if(!filters[i].possible((base[i]+step)%filters[i].m,target[i])){viable=false;break;}
                if(!viable)continue;
                ++roots_checked;
                Z s=start+step,d=s*s-z,root,rem;
                mpz_sqrtrem(root.get_mpz_t(),rem.get_mpz_t(),d.get_mpz_t());
                if(rem==0){std::cerr<<"unexpected square at "<<a<<'/'<<b<<'\n';return 3;}
            }
            Z stop=start+delta(levels), d=stop*stop-z;
            Z gap=floor_sqrt(d-1)+1;
            Z l=(stop-gap)/(2*a)+1, h=(stop+gap-1)/(2*a);
            auto inside=[&](const Z& x){Z t=2*a*x-stop;return t*t<d;};
            if(!inside(l)||!inside(h)||inside(l-1)||inside(h+1))return 4;
            l=std::max(l,lower); h=std::min(h,upper);
            total+=integer_count(l,h);low_half+=integer_count(l,std::min(h,midpoint));
            auto hit=std::lower_bound(known.begin(),known.end(),l,
                [](const auto& interval,const Z& point){return interval.second<point;});
            while(hit!=known.end() && hit->first<=h) {
                const Z left=std::max(l,hit->first),right=std::min(h,hit->second);
                overlap+=integer_count(left,right);
                overlap_low+=integer_count(left,std::min(right,midpoint));
                ++hit;
            }
            if(min_gap==0||gap*min_b<min_gap*b){min_gap=gap;min_a=a;min_b=b;}
            ++slopes;
        }
    }
    std::cout<<"{\"slopes\":"<<slopes<<",\"integer_square_roots_checked\":"<<roots_checked
             <<",\"square_hits\":0,\"odd_positions\":\""<<total<<"\",\"odd_at_or_below_midpoint\":\""<<low_half
             <<"\",\"min_gap_over_denominator_numerator\":\""<<min_gap<<"\",\"slope_at_minimum\":["<<min_a<<','<<min_b
             <<"],\"static_intervals\":"<<known.size()<<",\"overlap\":\""<<overlap<<"\",\"overlap_at_or_below_midpoint\":\""<<overlap_low<<"\"}\n";
}
