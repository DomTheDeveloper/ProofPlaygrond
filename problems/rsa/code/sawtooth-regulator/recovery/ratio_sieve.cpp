// Search a bounded list of multipliers for a square A^2 - k*N.
// Input is N, the length of the A interval, the number of multipliers, and the multipliers.
// The slope list is public; no comparison factors or expected answers are accepted.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr unsigned W = 64*3*5*7*11*13;
constexpr std::array<unsigned,6> initial_moduli{64,3,5,7,11,13};
constexpr std::array<std::array<unsigned,2>,7> paired{{{17,19},{23,29},{31,37},{41,43},{47,53},{59,61},{67,71}}};

unsigned inverse(unsigned a,unsigned m) {
    int x=0,y=1,b=m;
    int n=static_cast<int>(a%m);
    while(n) {
        int q=b/n;
        int tmp=b-q*n; b=n; n=tmp;
        tmp=x-q*y; x=y; y=tmp;
    }
    if(b!=1) throw std::runtime_error("nonunit wheel stride");
    return static_cast<unsigned>((x%static_cast<int>(m)+static_cast<int>(m))%static_cast<int>(m));
}

struct LocalSquares {
    unsigned p;
    std::vector<unsigned char> square;
    explicit LocalSquares(unsigned m):p(m),square(m) {
        for(unsigned a=0;a<m;++a) square[(a*a)%m]=1;
    }
    bool possible(unsigned x,unsigned c) const { return square[(x*x+p-c)%p]; }
};

struct MaskPair {
    LocalSquares first,second;
    unsigned m,scale;
    std::vector<Word> masks;
    std::vector<std::vector<Word>> first_tables,second_tables;
    static std::vector<std::vector<Word>> tables(const LocalSquares& local) {
        unsigned p=local.p;
        std::vector<std::vector<Word>> output(p,std::vector<Word>(p));
        for(unsigned c=0;c<p;++c) {
            for(unsigned w=0;w<p;++w) {
                Word mask=0;
                for(unsigned bit=0;bit<64;++bit) {
                    unsigned x=((64*w+bit)*(W%p))%p;
                    if(local.possible(x,c)) mask|=Word(1)<<bit;
                }
                output[c][w]=mask;
            }
        }
        return output;
    }
    MaskPair(unsigned p,unsigned q):first(p),second(q),m(p*q),scale(inverse(64ULL*W%(p*q),p*q)),
        masks(m),first_tables(tables(first)),second_tables(tables(second)) {}
    void refresh(const mpz_class& product) {
        const auto& f=first_tables[mpz_fdiv_ui(product.get_mpz_t(),first.p)];
        const auto& s=second_tables[mpz_fdiv_ui(product.get_mpz_t(),second.p)];
        unsigned i=0,j=0;
        for(auto& mask:masks) {
            mask=f[i]&s[j];
            if(++i==first.p)i=0;
            if(++j==second.p)j=0;
        }
    }
};

struct Search {
    mpz_class n;
    std::vector<LocalSquares> wheel,tail;
    std::vector<MaskPair> pairs;
    Word modulus_candidates=0,exact_tests=0,squares=0;
    explicit Search(mpz_class input):n(std::move(input)) {
        for(unsigned p:initial_moduli)wheel.emplace_back(p);
        for(auto pq:paired)pairs.emplace_back(pq[0],pq[1]);
        for(unsigned p=73;p<300;p+=2) {
            bool prime=true;
            for(unsigned i=3;i*i<=p;i+=2)if(p%i==0){prime=false;break;}
            if(prime)tail.emplace_back(p);
        }
    }
    std::vector<unsigned> wheel_classes(const mpz_class& prod) const {
        std::vector<unsigned> residues{0};
        unsigned m=1;
        for(const auto& f:wheel) {
            unsigned c=mpz_fdiv_ui(prod.get_mpz_t(),f.p);
            unsigned inv=inverse(m,f.p);
            std::vector<unsigned> next;
            for(unsigned x=0;x<f.p;++x)if(f.possible(x,c)) {
                for(unsigned r:residues) {
                    unsigned lift=((x+f.p-r%f.p)*inv)%f.p;
                    next.push_back(r+m*lift);
                }
            }
            residues.swap(next);
            m*=f.p;
        }
        return residues;
    }
    bool run(unsigned k,Word count,bool stop_after_factor) {
        mpz_class prod=n*k, floor;
        mpz_sqrt(floor.get_mpz_t(),prod.get_mpz_t());
        mpz_class start=floor;
        if(floor*floor<prod)++start;
        if(count==0)return false;
        for(auto& g:pairs)g.refresh(prod);
        std::vector<unsigned> tail_c;
        for(const auto& l:tail)tail_c.push_back(mpz_fdiv_ui(prod.get_mpz_t(),l.p));
        unsigned start_w=mpz_fdiv_ui(start.get_mpz_t(),W);
        std::array<unsigned,7> start_mod;
        for(unsigned j=0;j<7;++j)start_mod[j]=mpz_fdiv_ui(start.get_mpz_t(),pairs[j].m);
        auto residues=wheel_classes(prod);
        for(unsigned r:residues) {
            unsigned off=(r+W-start_w)%W;
            if(off>=count)continue;
            Word num=(count-1-off)/W+1,words=(num+63)/64;
            std::array<unsigned,7> shifts;
            for(unsigned j=0;j<7;++j) {
                auto& g=pairs[j];shifts[j]=(((off+start_mod[j])%g.m)*g.scale)%g.m;
            }
            for(Word w=0;w<words;) {
                Word length=words-w;
                for(unsigned j=0;j<7;++j) length=std::min<Word>(length,pairs[j].m-shifts[j]);
                const Word *a=&pairs[0].masks[shifts[0]],*b=&pairs[1].masks[shifts[1]],
                    *c=&pairs[2].masks[shifts[2]],*d=&pairs[3].masks[shifts[3]],
                    *e=&pairs[4].masks[shifts[4]],*f=&pairs[5].masks[shifts[5]],
                    *g=&pairs[6].masks[shifts[6]];
                for(Word t=0;t<length;++t) {
                    Word mask=a[t]&b[t]&c[t]&d[t]&e[t]&f[t]&g[t];
                    while(mask) {
                        unsigned bit=__builtin_ctzll(mask);mask&=mask-1;
                        Word jx=64*(w+t)+bit;
                        if(jx>=num)continue;
                        Word delta=off+W*jx;
                        ++modulus_candidates;
                        mpz_class A=start+delta;
                        bool allowed=true;
                        for(unsigned i=0;i<tail.size();++i) {
                            auto& l=tail[i];
                            if(!l.possible(mpz_fdiv_ui(A.get_mpz_t(),l.p),tail_c[i])) {allowed=false;break;}
                        }
                        if(!allowed)continue;
                        ++exact_tests;
                        mpz_class D=A*A-prod;
                        if(!mpz_perfect_square_p(D.get_mpz_t()))continue;
                        ++squares;
                        mpz_class z,fac;
                        mpz_sqrt(z.get_mpz_t(),D.get_mpz_t());
                        for(int sign:{1,-1}) {
                            mpz_class v=A+sign*z;
                            mpz_gcd(fac.get_mpz_t(),n.get_mpz_t(),v.get_mpz_t());
                            if(fac>1 && fac<n) {
                                std::cout<<"factor "<<k<<" "<<delta<<" "<<fac<<"\n";
                                if(stop_after_factor)return true;
                                break;
                            }
                        }
                    }
                }
                w+=length;
                for(unsigned j=0;j<7;++j) {shifts[j]+=length;if(shifts[j]==pairs[j].m)shifts[j]=0;}
            }
        }
        return false;
    }
};
int main(int argc,char** argv) {
    bool stop=argc==1;
    if(argc>2 || (argc==2 && std::string(argv[1])!="--all"))return 2;
    mpz_class n;
    Word width;
    unsigned count,k;
    if(!(std::cin>>n>>width>>count) || n<3 || !width || width>(Word(1)<<55))return 2;
    Search search(n);
    unsigned visited=0;
    while(visited<count && std::cin>>k) {
        ++visited;
        if(search.run(k,width,stop))break;
    }
    std::cout<<"counts "<<visited<<" "<<search.modulus_candidates<<" "<<search.exact_tests<<" "<<search.squares<<"\n";
}
