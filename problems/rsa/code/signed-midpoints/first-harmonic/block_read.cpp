// Locate one interval for a promised balanced semiprime, using only Jacobi zero tests.
// The polynomial shifts use Lagrange interpolation over Z/NZ. Only N is read on stdin.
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
    Z left=pack(a,stride),right=pack(b,stride);
    Z prod=left*right;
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
        List denominators(total), partial(total+1), inv(total);partial[0]=1;
        Z value=residue(alpha-d,n);
        for(size i=0;i<total;++i) {
            denominators[i]=value;partial[i+1]=partial[i]*value%n;
            if(++value==n)value=0;
        }
        Z recip=inverse(partial[total],n);
        for(size i=total;i>0;--i) {
            inv[i-1]=recip*partial[i-1]%n;recip=recip*denominators[i-1]%n;
        }
        Z numerator=partial[d+1];List().swap(partial);
        List sums=convolution_slice(w,inv,d,count,n);
        for(size j=0;j<count;++j) {
            if(j)numerator=numerator*denominators[j+d]%n*inv[j-1]%n;
            sums[j]=sums[j]*numerator%n;
        }
        return sums;
    }
};

struct Result { Z low,high;size block_size,available_blocks,blocks_visited,tests; };
static Result locate(const Z& n, size max_degree,size max_blocks,
                     const Z* from=nullptr,const Z* through=nullptr) {
    const size nbits=bits(n), k=(nbits+1)/2;
    if(n<15 || mpz_even_p(n.get_mpz_t()) || nbits!=2*k) throw std::runtime_error("expected an even bit length and an odd balanced product");
    Z root;mpz_sqrt(root.get_mpz_t(),n.get_mpz_t());Z low=root+1;
    Z qmin=Z(1)<<(k-1);Z upper=(qmin<<1)-1;
    if(from && through) {
        if(*from<low || *through>upper || *through<*from)
            throw std::invalid_argument("invalid subinterval");
        low=*from;upper=*through;
    }
    Z length=upper-low+1;
    if(length<=0 || !mpz_fits_ulong_p(length.get_mpz_t())) throw std::runtime_error("interval exceeds the run budget");
    size L=length.get_ui(), B=1;
    while(B<=max_degree/2 && 2*B<=L/(2*B))B*=2;
    const size J=1+(L-1)/B;
    if(J>max_blocks)throw std::runtime_error("block budget exceeded");
    if(Z(B)*B+B/2>=qmin || Z(J)+B>=qmin) throw std::runtime_error("public denominator bound failed");
    Progression grid(n,B);const Z inv_B=inverse(Z(B),n);
    // f_1(i)=low+B*i. Build f_(2d)(i)=f_d(i)f_d(i+d/B).
    List values{low%n,(low+B)%n};
    for(size d=1;d<B;d*=2) {
        List w=grid.weights(values);
        List tail=grid.evaluate(w,Z(d+1),d);
        values.insert(values.end(),tail.begin(),tail.end());
        List offset=grid.evaluate(w,inv_B*d%n,2*d+1);
        for(size i=0;i<values.size();++i) values[i]=values[i]*offset[i]%n;
    }
    const Z target_width=from ? Z(B) : Z(low/4096);
    const size width=std::max<size>(1,std::min(target_width,length).get_ui());
    const size group=std::max<size>(1,width/B);
    size start_group=0,tests=0;
    Z acc=1;List w;
    for(size start=0;start<J;) {
        size count;List extra;const List* current=&values;
        if(start==0) count=std::min(J,B+1);
        else {
            count=std::min(J-start,B);
            if(w.empty())w=grid.weights(values);
            extra=grid.evaluate(w,Z(start),count);current=&extra;
        }
        for(size i=0;i<count;++i) {
            const size end=start+i+1;
            acc=acc*(*current)[i]%n;
            if(end-start_group<group && end!=J)continue;
            ++tests;
            if(mpz_jacobi(acc.get_mpz_t(),n.get_mpz_t())==0) {
                Z a=low+start_group*Z(B), b=low+end*Z(B)-1;
                if(b>upper)b=upper;
                if(b-a+1>width) {
                    // Only tiny inputs need this final subdivision.
                    for(Z x=a;x<=b;x+=width) {
                        Z y=x+width-1;if(y>b)y=b;Z product=1;
                        for(Z v=x;v<=y;++v)product=product*v%n;
                        ++tests;
                        if(mpz_jacobi(product.get_mpz_t(),n.get_mpz_t())==0) {a=x;b=y;break;}
                    }
                }
                return {a,b,B,J,end,tests};
            }
            start_group=end;acc=1;
        }
        start+=count;
    }
    throw std::runtime_error("no nonunit in the promised range");
}

int main(int argc,char** argv) {
    try {
        size cap=argc>1?std::stoul(argv[1]):131072, budget=argc>2?std::stoul(argv[2]):6000000;
        if(cap==0 || cap>1048576 || budget==0 || budget>100000000)throw std::invalid_argument("invalid resource budget");
        Z n;if(!(std::cin>>n))throw std::runtime_error("missing input");
        Z a,b;
        const bool refine=(argc>3 && std::string(argv[3])=="subinterval");
        if(refine && !(std::cin>>a>>b)) throw std::runtime_error("missing subinterval");
        auto r=locate(n,cap,budget,refine?&a:nullptr,refine?&b:nullptr);
        std::cout<<"{\"low\":\""<<r.low<<"\",\"high\":\""<<r.high<<"\",\"block_size\":"<<r.block_size
                 <<",\"available_blocks\":"<<r.available_blocks<<",\"blocks_visited\":"<<r.blocks_visited
                 <<",\"jacobi_tests\":"<<r.tests<<"}\n";
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 2;}
}
