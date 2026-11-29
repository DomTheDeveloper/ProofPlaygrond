#pragma once
#include <array>
#include <cstdint>
#include <numeric>

// Division-free Montgomery products for odd moduli using one or two 64-bit limbs.
// The two-limb fast path is selected up to 127 bits, so adding two residues fits.
using U64 = std::uint64_t;
using U128 = unsigned __int128;

static Z as_integer(U128 a) {
    U64 words[2]={static_cast<U64>(a),static_cast<U64>(a>>64)};
    Z z;
    mpz_import(z.get_mpz_t(),2,-1,sizeof(U64),0,0,words);
    return z;
}
static U128 as_word(const Z& a) {
    U64 words[2]={0,0};
    mpz_export(words,nullptr,-1,sizeof(U64),0,0,a.get_mpz_t());
    return U128(words[1])<<64 | words[0];
}

class CompactMod {
    Z big_n, radix;
    U128 n;
    U64 coeff, nlo, nhi;
public:
    using Number = U128;
    explicit CompactMod(const Z& modulus)
        :big_n(modulus),n(as_word(modulus)),nlo(U64(n)),nhi(U64(n>>64)){
        U64 inverse=1;
        for(int i=0;i<6;i++) inverse*=2-nlo*inverse;
        coeff=0-inverse;
        radix=(Z(1)<<(nhi ? 128 : 64))%big_n;
    }
    Number encode(const Z& x) const {return as_word(x*radix%big_n);}
    Number add(Number a,Number b) const {U128 c=a+b;return c>=n ? c-n : c;}
    Number delta(Number a,Number b) const {return a>=b ? a-b : b-a;}
    Number mul(Number a,Number b) const {
        if(!nhi){
            U128 t=U128(U64(a))*U64(b),mn=U128(U64(t)*coeff)*nlo;
            U128 hi=(t>>64)+(mn>>64)+(U64(t)!=0);
            return hi>=n ? hi-n : hi;
        }
        const U64 aa[]={U64(a),U64(a>>64)}, bb[]={U64(b),U64(b>>64)}, nn[]={nlo,nhi};
        U64 t[5]={};
        for (int i=0;i<2;i++){
            U64 carry=0;
            for (int j=0;j<2;j++){
                U128 s=U128(aa[i])*bb[j]+t[i+j]+carry;
                t[i+j]=U64(s); carry=U64(s>>64);
            }
            t[i+2]=carry;
        }
        for (int i=0;i<2;i++){
            U64 multiple=t[i]*coeff,carry=0;
            for (int j=0;j<2;j++){
                U128 s=U128(multiple)*nn[j]+t[i+j]+carry;
                t[i+j]=U64(s);carry=U64(s>>64);
            }
            for(int k=i+2;carry && k<5;k++){
                U128 s=U128(t[k])+carry;t[k]=U64(s);carry=U64(s>>64);
            }
        }
        U128 out=U128(t[3])<<64|t[2];
        return (t[4] || out>=n) ? out-n : out;
    }
    Z divisor(Number a) const {
        if(!nhi) return Z(std::gcd(U64(a),nlo));
        return gcd(as_integer(a),big_n);
    }
};

class LargeMod {
    Z n;
public:
    using Number = Z;
    explicit LargeMod(const Z& modulus):n(modulus) {}
    Number encode(const Z& x) const {return x%n;}
    Number add(const Number& a,const Number& b) const {Z z=a+b;if(z>=n) z-=n;return z;}
    Number delta(const Number& a,const Number& b) const {return abs(a-b);}
    Number mul(const Number& a,const Number& b) const {return a*b%n;}
    Z divisor(const Number& a) const {return gcd(a,n);}
};

// The checkpoints are at doubling distances. The work budget and restart sequence
// are deterministic; only the independent factorial search is used in the proof.
template<class Arithmetic>
class Collision {
    using V = typename Arithmetic::Number;
    const Z& n;
    Arithmetic ar;
    size_t period=1,used=0,sequence=0;
    V point,anchor,offset,one;
    void restart(){
        ++sequence;
        point=ar.encode(Z(sequence)+1);
        anchor=point;
        offset=ar.encode(2*Z(sequence)-1);
        period=1;used=0;
    }
public:
    explicit Collision(const Z& modulus):n(modulus),ar(modulus),one(ar.encode(1)){restart();}
    Z run(size_t budget,Stats& stats){
        std::array<V,64> diff;
        while(budget){
            if(used==period){
                if(period>std::numeric_limits<size_t>::max()/2){restart();continue;}
                anchor=point; used=0; period*=2;
            }
            size_t count=std::min({budget,period-used,diff.size()});
            V product=one;
            for(size_t i=0;i<count;i++){
                point=ar.add(ar.mul(point,point),offset);
                diff[i]=ar.delta(point,anchor);
                product=ar.mul(product,diff[i]);
            }
            used+=count; budget-=count; stats.steps+=count;
            Z d=ar.divisor(product);
            if(d==1) continue;
            if(d<n) return d;
            for(size_t i=0;i<count;i++){
                d=ar.divisor(diff[i]);
                if(d>1 && d<n) return d;
            }
            stats.restarts++;
            restart();
        }
        return 1;
    }
};
