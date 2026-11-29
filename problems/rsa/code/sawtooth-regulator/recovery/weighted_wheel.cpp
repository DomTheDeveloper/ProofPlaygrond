// Enumerate a union of modular progressions and intersect independent square-residue masks.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr Word W = 64*3*7*11*13*17;
struct Filter { unsigned mod; std::vector<unsigned char> allowed; };
struct Group { std::vector<Word> masks; Word phase_scale; };

int main() {
    mpz_class c,b,a;
    Word count,first_word,past_word;
    if(!(std::cin>>c>>b>>a>>count>>first_word>>past_word)) return 2;
    const Word begin=64*first_word, end=std::min(count,64*past_word);
    auto filter = [&](unsigned m,Word stride) {
        Word str=stride%m;
        Word aa=mpz_fdiv_ui(a.get_mpz_t(),m)*str*str%m;
        Word bb=mpz_fdiv_ui(b.get_mpz_t(),m)*str%m;
        Word cc=mpz_fdiv_ui(c.get_mpz_t(),m);
        std::vector<unsigned char> squares(m,0),allowed(m,0);
        for(unsigned t=0;t<m;++t) squares[t*t%m]=1;
        for(unsigned t=0;t<m;++t) allowed[t]=squares[((aa*t+bb)*t+cc)%m];
        return Filter{m,std::move(allowed)};
    };
    std::vector<Filter> initial,extra;
    for(unsigned m:{64,3,7,11,13,17}) initial.push_back(filter(m,1));
    const std::array<std::vector<unsigned>,6> sets{{
        {19,23,29,31}, {37,41,43}, {47,53,59}, {61,67,71}, {73,79,83}, {89,97}
    }};
    std::array<Group,6> groups;
    for(unsigned i=0;i<sets.size();++i) {
        std::vector<Word> merged(1,~Word(0));
        for(unsigned p:sets[i]) {
            Filter fl=filter(p,W);
            if(std::count(fl.allowed.begin(),fl.allowed.end(),1)==p) continue;
            std::vector<Word> prime_masks(p,0);
            for(unsigned j=0;j<p;++j) for(unsigned k=0;k<64;++k)
                if(fl.allowed[(64*j+k)%p]) prime_masks[j] |= Word(1)<<k;
            auto prev=std::move(merged);
            merged.resize(prev.size()*p);
            unsigned k=0; Word l=0;
            for(auto& mask:merged) {
                mask=prev[l]&prime_masks[k];
                if(++l==prev.size()) l=0;
                if(++k==p) k=0;
            }
        }
        mpz_class phase=64*W,period=merged.size(),inv;
        if(period>1 && !mpz_invert(inv.get_mpz_t(),phase.get_mpz_t(),period.get_mpz_t())) return 3;
        groups[i]=Group{std::move(merged),inv.get_ui()};
    }
    for(unsigned p=101;p<384;p+=2) {
        bool prime=true;
        for(unsigned d=3;d*d<=p;d+=2) if(p%d==0) { prime=false; break; }
        if(prime) extra.push_back(filter(p,1));
    }
    Word survivors=0,checks=0,hits=0;
    for(Word r=0;r<std::min(W,end);++r) {
        bool allowed=true;
        for(auto& fl:initial) if(!fl.allowed[r%fl.mod]) { allowed=false; break; }
        if(!allowed) continue;
        Word low=begin>r?(begin-r+W-1)/W:0;
        Word high=(end-1-r)/W;
        if(low>high) continue;
        Word wi=low/64, last=high/64+1;
        std::array<Word,6> offsets;
        for(unsigned j=0;j<6;++j)
            offsets[j]=(wi+r*groups[j].phase_scale)%groups[j].masks.size();
        while(wi<last) {
            Word run=last-wi;
            for(unsigned j=0;j<6;++j) run=std::min(run,groups[j].masks.size()-offsets[j]);
            const auto* m0=groups[0].masks.data()+offsets[0]; const auto* m1=groups[1].masks.data()+offsets[1];
            const auto* m2=groups[2].masks.data()+offsets[2]; const auto* m3=groups[3].masks.data()+offsets[3];
            const auto* m4=groups[4].masks.data()+offsets[4]; const auto* m5=groups[5].masks.data()+offsets[5];
            for(Word j=0;j<run;++j) {
                Word mask=m0[j]&m1[j]&m2[j]&m3[j]&m4[j]&m5[j];
                while(mask) {
                    unsigned bit=__builtin_ctzll(mask);
                    mask &= mask-1;
                    Word w=(wi+j)*64+bit;
                    if(w<low || w>high) continue;
                    Word t=W*w+r;
                    ++survivors;
                    bool pass=true;
                    for(auto& fl:extra) if(!fl.allowed[t%fl.mod]) { pass=false; break; }
                    if(!pass) continue;
                    ++checks;
                    mpz_class z=(a*t+b)*t+c;
                    if(mpz_perfect_square_p(z.get_mpz_t())) { std::cout<<"hit "<<t<<"\n"; ++hits; }
                }
            }
            wi+=run;
            for(unsigned j=0;j<6;++j) {
                offsets[j]+=run;
                if(offsets[j]==groups[j].masks.size()) offsets[j]=0;
            }
        }
    }
    std::cout<<"counts "<<survivors<<" "<<checks<<" "<<hits<<"\n";
}
