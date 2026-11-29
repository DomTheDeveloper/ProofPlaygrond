// Filter every index in one exact range before calling GMP's integer square test.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using word = std::uint64_t;
struct Filter { unsigned prime; std::vector<unsigned char> ok; };
struct Group { std::vector<word> masks; };

int main() {
    mpz_class constant, linear, quadratic;
    word count, first_word, past_word;
    if (!(std::cin >> constant >> linear >> quadratic >> count >> first_word >> past_word)) return 2;
    const std::array<std::vector<unsigned>,6> sets{{
        {3,7,11,13,17}, {19,23,29,31}, {37,41,43}, {47,53,59}, {61,67}, {71,73}
    }};
    auto make_filter = [&](unsigned p) {
        unsigned a=mpz_fdiv_ui(quadratic.get_mpz_t(),p), b=mpz_fdiv_ui(linear.get_mpz_t(),p);
        unsigned c=mpz_fdiv_ui(constant.get_mpz_t(),p);
        std::vector<unsigned char> squares(p,0), ok(p,0);
        for(unsigned i=0;i<p;++i) squares[i*i%p]=1;
        for(unsigned i=0;i<p;++i) ok[i]=squares[((a*i+b)*i+c)%p];
        return Filter{p,ok};
    };
    std::array<Group,6> groups;
    for(unsigned k=0;k<sets.size();++k) {
        word length=1;
        std::vector<std::vector<word>> per_prime;
        std::vector<unsigned> periods;
        for(unsigned p:sets[k]) {
            auto f=make_filter(p);
            if(std::count(f.ok.begin(),f.ok.end(),1)==p) continue;
            length*=p;
            periods.push_back(p);
            std::vector<word> masks(p,0);
            for(unsigned i=0;i<p;++i) for(unsigned bit=0;bit<64;++bit)
                if(f.ok[(64*i+bit)%p]) masks[i] |= word(1)<<bit;
            per_prime.push_back(std::move(masks));
        }
        groups[k].masks.assign(length,~word(0));
        for(unsigned r=0;r<per_prime.size();++r) {
            unsigned j=0;
            for(word& mask:groups[k].masks) {
                mask &= per_prime[r][j];
                if(++j==periods[r]) j=0;
            }
        }
    }
    std::vector<Filter> extra;
    for(unsigned p=79;p<384;p+=2) {
        bool prime=true;
        for(unsigned d=3;d*d<=p;d+=2) if(p%d==0) {prime=false;break;}
        if(prime) extra.push_back(make_filter(p));
    }
    std::array<word,6> offsets;
    for(unsigned i=0;i<6;++i) offsets[i]=first_word%groups[i].masks.size();
    word after_words=0,exact_checks=0,hits=0;
    for(word wi=first_word;wi<past_word;) {
        word run=past_word-wi;
        for(unsigned i=0;i<6;++i) run=std::min(run,groups[i].masks.size()-offsets[i]);
        const auto* a=groups[0].masks.data()+offsets[0]; const auto* b=groups[1].masks.data()+offsets[1];
        const auto* c=groups[2].masks.data()+offsets[2]; const auto* d=groups[3].masks.data()+offsets[3];
        const auto* e=groups[4].masks.data()+offsets[4]; const auto* f=groups[5].masks.data()+offsets[5];
        for(word i=0;i<run;++i) {
            word mask=a[i]&b[i]&c[i]&d[i]&e[i]&f[i];
            while(mask) {
                unsigned bit=__builtin_ctzll(mask);
                mask &= mask-1;
                word t=(wi+i)*64+bit;
                if(t>=count) continue;
                ++after_words;
                bool good=true;
                for(const auto& sieve:extra) if(!sieve.ok[t%sieve.prime]) {good=false;break;}
                if(!good) continue;
                ++exact_checks;
                mpz_class z=(quadratic*t+linear)*t+constant;
                if(mpz_perfect_square_p(z.get_mpz_t())) { std::cout<<"hit "<<t<<"\n"; ++hits; }
            }
        }
        wi+=run;
        for(unsigned i=0;i<6;++i) {
            offsets[i]+=run;
            if(offsets[i]==groups[i].masks.size()) offsets[i]=0;
        }
    }
    std::cout<<"counts "<<after_words<<" "<<exact_checks<<" "<<hits<<"\n";
}
