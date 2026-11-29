// Verify that two finite lists of modular fingerprints have empty intersection.
// Input supplies an odd N, two CRT modulus lists, and two repetition counts.
// This checker outputs counts only. It stores no candidate factor or exponent.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = unsigned long;
static_assert(sizeof(Word) >= 8);

struct Wing {
    std::vector<Word> mods;
    Word period=1;
};

Wing read_wing() {
    std::size_t count;
    if (!(std::cin >> count) || count > 32) throw std::runtime_error("bad modulus count");
    Wing w;
    for (std::size_t i=0; i<count; ++i) {
        Word m;
        if (!(std::cin >> m) || m<2 || m>4096 || std::gcd(w.period,m)!=1 ||
            w.period>std::numeric_limits<Word>::max()/m) throw std::runtime_error("bad local modulus");
        w.mods.push_back(m);
        w.period *= m;
    }
    return w;
}

std::vector<Word> offsets(const mpz_class& n, const mpz_class& anchor,
                          const Wing& w, Word other, bool negative) {
    Word period=1;
    std::vector<Word> out{0};
    for (Word m : w.mods) {
        const Word two=2*m, residue=mpz_fdiv_ui(n.get_mpz_t(),two);
        const Word a=mpz_fdiv_ui(anchor.get_mpz_t(),m);
        std::vector<bool> squares(two), permitted(m);
        for (Word d=0; d<two; ++d) squares[d*d%two]=true;
        for (Word j=0; j<m; ++j) {
            Word v=(other%m)*j%m;
            Word h=(a+(negative ? m-v : v))%m;
            permitted[j]=squares[(h*h+two-residue)%two];
        }
        // Independently lift allowed digits instead of combining sum residues.
        std::vector<std::vector<Word>> digits(m);
        for (Word r=0; r<m; ++r)
            for (Word t=0; t<m; ++t)
                if (permitted[(r+(period%m)*t)%m]) digits[r].push_back(t);
        std::vector<Word> next;
        next.reserve(out.size()*digits[0].size());
        for (Word r : out)
            for (Word t : digits[r%m]) next.push_back(r+period*t);
        out.swap(next);
        period*=m;
    }
    std::sort(out.begin(),out.end());
    return out;
}

mpz_class power(const mpz_class& base, Word exp, const mpz_class& n) {
    mpz_class value;
    mpz_powm_ui(value.get_mpz_t(),base.get_mpz_t(),exp,n.get_mpz_t());
    return value;
}

void multiply(mpz_class& out,const mpz_class& x,const mpz_class& y,const mpz_class& n) {
    mpz_mul(out.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
    mpz_mod(out.get_mpz_t(),out.get_mpz_t(),n.get_mpz_t());
}

template<class Visitor>
void walk(const std::vector<Word>& indices,const mpz_class& step,const mpz_class& n,Visitor visit) {
    std::map<Word,mpz_class> steps;
    Word previous=0;
    mpz_class value=1;
    for (Word index : indices) {
        Word gap=index-previous;
        auto it=steps.find(gap);
        if (it==steps.end()) it=steps.emplace(gap,power(step,gap,n)).first;
        multiply(value,value,it->second,n);
        visit(value);
        previous=index;
    }
}

int main() {
    try {
        mpz_class n;
        std::cin >> n;
        Wing left=read_wing(),right=read_wing();
        Word k,l;
        std::cin >> k >> l;
        if (!std::cin || k==0 || l==0 || n<5 || mpz_even_p(n.get_mpz_t()) ||
            std::gcd(left.period,right.period)!=1 || mpz_divisible_ui_p(n.get_mpz_t(),3))
            throw std::runtime_error("invalid checker parameters");
        const mpz_class period=mpz_class(left.period)*right.period;
        mpz_class anchor;
        mpz_sqrt(anchor.get_mpz_t(),n.get_mpz_t());
        if (anchor*anchor<n) ++anchor;
        // Euler's identity with base 3 and exponent p+q, starting at 2*anchor.
        const mpz_class base=9;
        const mpz_class exp=n+1-2*anchor;
        mpz_class target,lift,giant_step;
        mpz_class three=3;
        mpz_powm(target.get_mpz_t(),three.get_mpz_t(),exp.get_mpz_t(),n.get_mpz_t());
        mpz_powm(lift.get_mpz_t(),base.get_mpz_t(),period.get_mpz_t(),n.get_mpz_t());
        const mpz_class forwards=power(lift,k,n);
        if (!mpz_invert(giant_step.get_mpz_t(),forwards.get_mpz_t(),n.get_mpz_t()))
            throw std::runtime_error("group element not invertible");
        auto ix=offsets(n,anchor,left,right.period,false);
        std::vector<Word> baby;
        baby.reserve(ix.size()*k);
        mpz_class value;
        walk(ix,power(base,right.period,n),n,[&](const mpz_class& x) {
            value=x;
            for (Word r=0; r<k; ++r) {
                baby.push_back(mpz_get_ui(value.get_mpz_t()));
                if (r+1<k) multiply(value,value,lift,n);
            }
        });
        std::sort(baby.begin(),baby.end());
        // The subtractive CRT representation is z=Vi-Uj+(s+k*t)UV.
        auto jx=offsets(n,anchor,right,left.period,true);
        Word matches=0,lookups=0;
        walk(jx,power(base,left.period,n),n,[&](const mpz_class& y) {
            multiply(value,target,y,n);
            for (Word r=0; r<l; ++r) {
                ++lookups;
                if (std::binary_search(baby.cbegin(),baby.cend(),mpz_get_ui(value.get_mpz_t()))) ++matches;
                if (r+1<l) multiply(value,value,giant_step,n);
            }
        });
        std::cout << "covered_H " << (mpz_class(k)*l-1)*period
                  << "\nbaby_entries " << baby.size()
                  << "\ngiant_lookups " << lookups
                  << "\ncommon_fingerprints " << matches << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
