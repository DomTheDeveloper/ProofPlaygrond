// Deterministic Pollard--Strassen factorial blocks on the odd integers.
// Build: c++ -O3 -std=c++17 block_factor.cpp -lgmpxx -lgmp -o block_factor
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using Vec = std::vector<Z>;
using Bytes = std::vector<unsigned char>;

static Z gcd(const Z& a, const Z& b) {
    Z d;
    mpz_gcd(d.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return d;
}
static Z root(const Z& n) {
    Z d;
    mpz_sqrt(d.get_mpz_t(), n.get_mpz_t());
    return d;
}
static size_t byte_count(size_t slots, size_t stride) {
    if (stride && slots>std::numeric_limits<size_t>::max()/stride)
        throw std::length_error("convolution exceeds the address space");
    return slots*stride;
}
// Every slot is assigned once. Zero-filled high bytes represent leading zeroes.
class FixedSlots {
    size_t width;
    Bytes bytes;
public:
    FixedSlots(size_t count, size_t stride):width(stride),bytes(byte_count(count,stride)) {}
    void write(size_t i, const Z& value) {
        mpz_export(bytes.data()+i*width,nullptr,-1,1,0,0,value.get_mpz_t());
    }
    void read(size_t i, Z& value) const {
        mpz_import(value.get_mpz_t(),width,-1,1,0,0,bytes.data()+i*width);
    }
    Z integer() const {
        Z packed;
        mpz_import(packed.get_mpz_t(),bytes.size(),-1,1,0,0,bytes.data());
        return packed;
    }
};

struct Stats {
    size_t shifts=0, max_degree=0, max_index=0, steps=0, restarts=0, gap_steps=0, winning_checks=0, multiplier=0;
    const char* path="blocks";
};
struct Found {Z factor;};

#include "collision.hpp"

// Interpolate degree m from samples 0..m at m+1..end, all modulo n.
// If a denominator fails to invert, its gcd already contains factor information.
static void extend(Vec& v, size_t end, const Z& n, Stats& stats) {
    const size_t m=v.size()-1;
    if (end<=m) return;
    stats.shifts++;
    stats.max_degree=std::max(stats.max_degree,m);
    stats.max_index=std::max(stats.max_index,end);
    const size_t residue_bytes=(mpz_sizeinbase(n.get_mpz_t(),2)+7)/8;
    FixedSlots factorial(end+1,residue_bytes),inverse_factorial(end+1,residue_bytes);
    Z f=1, inv=0, left=0, right=0, value=0;
    factorial.write(0,f);
    for(size_t i=1;i<=end;i++) {
        f=f*i%n;
        factorial.write(i,f);
    }
    if (!mpz_invert(inv.get_mpz_t(),f.get_mpz_t(),n.get_mpz_t())) {
        Z d=gcd(f,n);
        if(d<n) throw Found{d};
        for(size_t i=2;i<=end;i++) {
            d=gcd(Z(i),n);
            if(d>1 && d<n) throw Found{d};
        }
        throw std::logic_error("cannot isolate a nonunit denominator");
    }
    inverse_factorial.write(end,inv);
    for(size_t i=end;i>0;i--) {
        inv=inv*i%n;
        inverse_factorial.write(i-1,inv);
    }
    // Carry-free polynomial convolution. Form its operands without per-slot GMP allocations.
    const Z bound=Z(m+1)*(n-1)*(n-1);
    const size_t stride=(mpz_sizeinbase(bound.get_mpz_t(),2)+7)/8;
    Z packed;
    {
        FixedSlots weights(m+1,stride);
        for(size_t i=0;i<=m;i++) {
            inverse_factorial.read(i,left);
            inverse_factorial.read(m-i,right);
            value=v[i]*left%n*right%n;
            if(((m-i)&1) && value!=0) value=n-value;
            weights.write(i,value);
        }
        packed=weights.integer();
    }
    Z reciprocal_coeffs;
    {
        FixedSlots reciprocals(end+1,stride);
        for(size_t i=1;i<=end;i++) {
            factorial.read(i-1,left);
            inverse_factorial.read(i,right);
            value=left*right%n;
            reciprocals.write(i,value);
        }
        reciprocal_coeffs=reciprocals.integer();
    }
    packed*=reciprocal_coeffs;
    Z().swap(reciprocal_coeffs);
    // Keep the requested middle coefficients, freeing the big product before resizing v.
    const size_t skip=byte_count(m+1,stride), kept=byte_count(end-m,stride);
    mpz_fdiv_q_2exp(packed.get_mpz_t(),packed.get_mpz_t(),byte_count(skip,8));
    mpz_fdiv_r_2exp(packed.get_mpz_t(),packed.get_mpz_t(),byte_count(kept,8));
    Bytes coefficients(kept);
    mpz_export(coefficients.data(),nullptr,-1,1,0,0,packed.get_mpz_t());
    Z().swap(packed);
    v.resize(end+1);
    for(size_t x=m+1;x<=end;x++){
        mpz_import(value.get_mpz_t(),stride,-1,1,0,0,coefficients.data()+(x-m-1)*stride);
        factorial.read(x,left);
        inverse_factorial.read(x-m-1,right);
        v[x]=value%n*left%n*right%n;
    }
}
static Z check(const Vec& v,size_t begin,size_t end,size_t m,const Z& n) {
    if (begin>=end) return 1;
    Z product=1;
    for(size_t i=begin;i<end;i++) product=product*v[i]%n;
    Z d=gcd(product,n);
    if(d<n) return d;
    for(size_t i=begin;i<end;i++){
        d=gcd(v[i],n);
        if(d>1 && d<n) return d;
        if(d==n) {
            Z a=2*Z(i)*m+1;
            for(size_t j=0;j<m;j++,a+=2) {
                d=gcd(a,n);
                if(d>1 && d<n) return d;
            }
        }
    }
    return 1;
}
// For each multiplier k a single stream tests every coprime allocation k=a*b.
// A hit uses (ap+bq)^2 - 4kN = (ap-bq)^2. Inputs contain only N.
class GapSearch {
    struct Track {size_t k, tested; Z x, difference; bool exhausted;};
    const Z& n;
    std::vector<Track> tracks;
public:
    GapSearch(const Z& number, bool active):n(number) {
        if(!active) return;
        for(size_t k=1;k<=6;++k) {
            Z four=4*k*n;
            Z x=root(four);
            if(x*x<four) ++x;
            // Coprime a,b are both odd for odd k, and opposite in parity for even k.
            if(bool(mpz_odd_p(x.get_mpz_t()))!=(k%2==0)) ++x;
            tracks.push_back({k,0,x,x*x-four,false});
        }
    }
    Z run(size_t per_track, Stats& stats) {
        for(Track& t:tracks) {
            if(t.exhausted) continue;
            for(size_t i=0;i<per_track;i++) {
                ++stats.gap_steps; ++t.tested;
                if(mpz_perfect_square_p(t.difference.get_mpz_t())) {
                    Z u=(t.x-root(t.difference))/2;
                    Z factor=gcd(u,n);
                    if(factor>1 && factor<n) {
                        stats.winning_checks=t.tested;
                        stats.multiplier=t.k;
                        return factor;
                    }
                    if(u==1){t.exhausted=true;break;}
                }
                t.difference+=4*t.x+4;
                t.x+=2;
            }
        }
        return 1;
    }
};

template<class Arithmetic>
static Z stages(const Z& n, const Z& bound, Stats& stats,size_t per_stage) {
    Collision<Arithmetic> collision(n);
    if(per_stage) {
        for(unsigned p:{3u,5u}) {
            if(n>p && mpz_divisible_ui_p(n.get_mpz_t(),p)) {stats.path="small-prime";return Z(p);}
        }
    }
    GapSearch gaps(n,per_stage!=0);
    const Z odds=(bound+1)/2;
    size_t m=1, checked=0;
    Vec v={1,3%n};
    try {
        while(true){
            if(m>(std::numeric_limits<size_t>::max()-2)/4)
                throw std::length_error("block indices exceed the address space");
            if(per_stage){
                if (m>std::numeric_limits<size_t>::max()/std::max(size_t(64),per_stage))
                    throw std::length_error("collision budget exceeds the address space");
                if(Z d=gaps.run(64*m,stats);d!=1){stats.path="gap";return d;}
                if(Z d=collision.run(per_stage*m,stats);d!=1){stats.path="collision";return d;}
            }
            // v[i] covers odds indexed from i*m through (i+1)*m-1.
            const Z need=(odds+m-1)/m;
            const bool finish=need<=4*m+2;
            size_t end=finish ? need.get_ui() : 4*m+2;
            size_t available=std::min(end,v.size());
            if(Z d=check(v,checked,available,m,n);d!=1) return d;
            if(available<end) {
                extend(v,end-1,n,stats);
                if(Z d=check(v,available,end,m,n);d!=1) return d;
            }
            if(finish) return 1;
            // P_(2m)(i*2m) = P_m((2i)*m) * P_m((2i+1)*m).
            Vec next(2*m+1);
            for(size_t i=0;i<next.size();i++) next[i]=v[2*i]*v[2*i+1]%n;
            m*=2;
            checked=next.size();
            v.swap(next);
        }
    } catch(const Found& f) { return f.factor; }
}
static Z split(const Z& n, Stats& stats, size_t budget) {
    if(n<2) throw std::invalid_argument("N must be at least two");
    if(n%2==0){stats.path="even";return n==2 ? Z(1) : Z(2);}
    Z bound=root(n);
    if(bound*bound==n){stats.path="square";return bound;}
    if(mpz_sizeinbase(n.get_mpz_t(),2)<=127) return stages<CompactMod>(n,bound,stats,budget);
    return stages<LargeMod>(n,bound,stats,budget);
}

#ifndef BLOCK_FACTOR_TEST
int main(int argc,char** argv) {
    if(argc<2){std::cerr<<"usage: block_factor [--blocks | --budget=STEPS] N [N ...]\n";return 2;}
    try {
        std::string flag=argv[1];
        size_t budget=1024;
        int first=1;
        if(flag=="--blocks"){budget=0;first=2;}
        else if(flag.rfind("--budget=",0)==0){
            auto value=flag.substr(9);
            if (value.empty() || value.find_first_not_of("0123456789")!=std::string::npos)
                throw std::invalid_argument("budget must be a nonnegative integer");
            budget=std::stoull(value);
            first=2;
        }
        if(first==argc) throw std::invalid_argument("missing integer");
        for(int i=first;i<argc;i++){
            Z n(argv[i]); Stats stats;
            auto start=std::chrono::steady_clock::now();
            Z d=split(n,stats,budget);
            double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
            if(d!=1 && (d>=n || n%d!=0)) throw std::logic_error("invalid split");
            Z q=n/d;
            if(q<d) std::swap(q,d);
            std::cout<<n<<" "<<d<<" "<<q<<" "<<stats.shifts<<" "<<stats.max_degree
                     <<" "<<stats.max_index<<" "<<sec<<" "<<stats.steps<<" "<<stats.restarts<<" "<<stats.path<<" "<<stats.gap_steps<<" "<<stats.multiplier<<" "<<stats.winning_checks<<std::endl;
        }
    } catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

#endif
