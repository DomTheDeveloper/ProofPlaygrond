#pragma once
// Shared polynomial grid from the preceding first-harmonic experiment.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using List = std::vector<Z>;
using size = std::size_t;

static size bits(const Z& n) { return mpz_sizeinbase(n.get_mpz_t(),2); }
static Z residue(const Z& a,const Z& n) { Z r; mpz_mod(r.get_mpz_t(),a.get_mpz_t(),n.get_mpz_t());return r; }
static Z inverse(const Z& x,const Z& n) {
    Z r;
    if (!mpz_invert(r.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t()))
        throw std::runtime_error("nonunit in interpolation");
    return r;
}

// Pack coefficients into disjoint slots. The slot width prevents carries between
// coefficients of the ordinary polynomial product, before reduction modulo N.
static Z pack(const List& coeffs,size stride) {
    std::vector<unsigned long> words(coeffs.size()*stride);
    for (size i=0;i<coeffs.size();++i)
        mpz_export(words.data()+i*stride,nullptr,-1,sizeof(unsigned long),0,0,coeffs[i].get_mpz_t());
    Z result;
    mpz_import(result.get_mpz_t(),words.size(),-1,sizeof(unsigned long),0,0,words.data());
    return result;
}

static List convolution_slice(const List& a,const List& b,size first,size count,const Z& n) {
    const size wordbits=8*sizeof(unsigned long);
    const size overlap=std::min(a.size(),b.size());
    const size stride=(2*bits(n)+bits(Z(overlap))+wordbits-1)/wordbits;
    Z prod;
    { Z left=pack(a,stride),right=pack(b,stride); prod=left*right; }
    std::vector<unsigned long> words((a.size()+b.size())*stride);
    mpz_export(words.data(),nullptr,-1,sizeof(unsigned long),0,0,prod.get_mpz_t());
    List result(count);
    for (size i=0;i<count;++i) {
        mpz_import(result[i].get_mpz_t(),stride,-1,sizeof(unsigned long),0,0,words.data()+(first+i)*stride);
        mpz_mod(result[i].get_mpz_t(),result[i].get_mpz_t(),n.get_mpz_t());
    }
    return result;
}

class Progression {
    Z n;
    List inv_factorial;
public:
    Progression(const Z& modulus,size degree):n(modulus),inv_factorial(degree+1) {
        Z f=1;
        for(size j=1;j<=degree;++j)f=f*j%n;
        inv_factorial[degree]=inverse(f,n);
        for(size j=degree;j>0;--j)inv_factorial[j-1]=inv_factorial[j]*j%n;
    }
    List weights(const List& values) const {
        size d=values.size()-1;List w(d+1);
        for(size i=0;i<=d;++i) {
            w[i]=values[i]*inv_factorial[i]%n*inv_factorial[d-i]%n;
            if((d-i)%2 && w[i]!=0) w[i]=n-w[i];
        }
        return w;
    }
    List evaluate(const List& w,const Z& alpha,size count) const {
        const size d=w.size()-1, total=count+d;
        List partial(total+1),inv(total);partial[0]=1;
        Z value=residue(alpha-d,n);
        for(size i=0;i<total;++i) {
            partial[i+1]=partial[i]*value%n;
            if(++value==n)value=0;
        }
        Z recip=inverse(partial[total],n);
        for(size i=total;i>0;--i) {
            if(value==0)value=n;
            --value;
            inv[i-1]=recip*partial[i-1]%n;recip=recip*value%n;
        }
        Z numerator=partial[d+1];List().swap(partial);
        List sums=convolution_slice(w,inv,d,count,n);
        value=residue(alpha,n);
        for(size j=0;j<count;++j) {
            if(j) {
                if(++value==n)value=0;
                numerator=numerator*value%n*inv[j-1]%n;
            }
            sums[j]=sums[j]*numerator%n;
        }
        return sums;
    }
};

