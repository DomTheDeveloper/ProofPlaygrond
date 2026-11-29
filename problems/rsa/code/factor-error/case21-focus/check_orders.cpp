// Alternate calculation for case 21: segmented primes, one exponent at a time,
// then a fixed-stride table, independent of the prime-gap and Lucas-trace code.
#include <gmpxx.h>
#include <cmath>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using Z=mpz_class;
struct Pair { Z x, y; };
Z reduce(const Z& x,const Z& n) {Z r;mpz_mod(r.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t());return r;}
Pair multiply(const Pair& a,const Pair& b,const Z& n) {
    return {reduce(a.x*b.x+3*a.y*b.y,n),reduce(a.x*b.y+a.y*b.x,n)};
}
Pair raise_pair(Pair base,const Z& exponent,const Z& n) {
    Pair value{1,0};
    const size_t bits=mpz_sizeinbase(exponent.get_mpz_t(),2);
    for (size_t i=0;i<bits;++i) {
        if(mpz_tstbit(exponent.get_mpz_t(),i)) value=multiply(value,base,n);
        // Norm one gives x^2+3*y^2 = 2*x^2-1.
        if(i+1<bits) base={reduce(2*base.x*base.x-1,n),reduce(2*base.x*base.y,n)};
    }
    return value;
}
std::vector<int> segmented_primes(int end) {
    std::vector<int> base;
    for (int k=2;k*k<=end;++k) {
        bool prime=true;
        for (int p:base) {if(p*p>k) break; if(k%p==0) {prime=false;break;}}
        if(prime)base.push_back(k);
    }
    constexpr int size=65536;
    std::vector<int> out;
    for(int low=2;low<=end;low+=size) {
        int high=std::min(end+1,low+size);
        std::vector<char> marked(high-low,0);
        for(int p:base) {
            int first=std::max(p*p,((low+p-1)/p)*p);
            for(int v=first;v<high;v+=p)marked[v-low]=1;
        }
        for(int v=low;v<high;++v)if(!marked[v-low])out.push_back(v);
    }
    return out;
}
int main(int argc,char** argv) {
    if(argc!=2 || (std::string(argv[1])!="quadratic" && std::string(argv[1])!="minus")) return 2;
    const bool torus=std::string(argv[1])=="quadratic";
    const int cutoff=torus?20000:100000, end=torus?2000000:100000000;
    Z n,ref1,ref2;
    if(!(std::cin>>n>>ref1>>ref2)) return 2;
    auto primes=segmented_primes(end);
    const Z limit=Z(1)<<2048;
    Z a=2; Pair w{2,1};
    for(int p:primes) {
        if(p>cutoff)break;
        unsigned k=(unsigned)(2048/std::log2((double)p));
        Z power;mpz_ui_pow_ui(power.get_mpz_t(),p,k);
        while(power>limit)power/=p;
        while(power*p<=limit)power*=p;
        if(torus) w=raise_pair(w,power,n);
        else mpz_powm(a.get_mpz_t(),a.get_mpz_t(),power.get_mpz_t(),n.get_mpz_t());
    }
    if((torus?reduce(2*w.x,n):a)!=ref1) return 3;
    constexpr int stride=1024;
    Z product=1; int group=0;size_t checked=0;
    if(!torus) {
        Z giant=1;std::vector<Z> baby(stride+1);baby[0]=1;
        for(int j=1;j<=stride;++j)baby[j]=reduce(baby[j-1]*a,n);
        for(int p:primes)if(p>cutoff) {
            while(group<p/stride){giant=reduce(giant*baby[stride],n);++group;}
            product=reduce(product*(reduce(giant*baby[p%stride],n)-1),n);++checked;
        }
    } else {
        Pair giant{1,0};std::vector<Pair> baby(stride+1);baby[0]={1,0};
        for(int j=1;j<=stride;++j)baby[j]=multiply(baby[j-1],w,n);
        for(int p:primes)if(p>cutoff) {
            while(group<p/stride){giant=multiply(giant,baby[stride],n);++group;}
            Pair value=multiply(giant,baby[p%stride],n);
            product=reduce(product*(2*value.x-2),n);++checked;
        }
    }
    if(product!=ref2)return 4;
    Z u=ref1-(torus?2:1),g1,g2;mpz_gcd(g1.get_mpz_t(),u.get_mpz_t(),n.get_mpz_t());mpz_gcd(g2.get_mpz_t(),product.get_mpz_t(),n.get_mpz_t());
    std::cout<<"{\"mode\":\""<<argv[1]<<"\",\"stage_two_primes\":"<<checked<<",\"matching_residues\":true,\"gcd_first\":\""<<g1<<"\",\"gcd_product\":\""<<g2<<"\"}\n";
}
