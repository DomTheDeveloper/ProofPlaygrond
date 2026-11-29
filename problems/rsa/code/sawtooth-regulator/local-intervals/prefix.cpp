#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <string>

struct Denominators {
    mpz_class old_lo=1,lo=0,old_hi=1,hi=0;
    unsigned long shift=0;
    void advance(const mpz_class &a) {
        mpz_class next_lo=a*lo+old_lo, next_hi=a*hi+old_hi;
        old_lo=lo; lo=next_lo; old_hi=hi; hi=next_hi;
        size_t bits=mpz_sizeinbase(hi.get_mpz_t(),2);
        if(bits>128) {
            size_t drop=bits-128;
            old_lo >>= drop; lo >>= drop;
            mpz_cdiv_q_2exp(old_hi.get_mpz_t(),old_hi.get_mpz_t(),drop);
            mpz_cdiv_q_2exp(hi.get_mpz_t(),hi.get_mpz_t(),drop);
            shift+=drop;
        }
    }
};

int main(int argc,char **argv) {
    if(argc!=3) return 1;
    unsigned long limit=std::stoul(argv[1]),m=std::stoul(argv[2]);
    mpz_class n;
    if(!(std::cin>>n) || n<3 || m==0 || limit==0) return 1;
    mpz_class d=n*m,root;
    mpz_sqrt(root.get_mpz_t(),d.get_mpz_t());
    if(root*root==d) return 2;
    mpz_class p=0,q=1,product=1,block=1,g=1,temp,digit,p1,q1;
    std::vector<mpz_class> norms;
    Denominators denominator;
    unsigned long checked=0,center_hits=0,isolated_at=0;
    mpz_class found=0;
    while(checked<limit && found==0) {
        digit=(root+p)/q;
        p1=digit*q-p;
        temp=d-p1*p1;
        mpz_divexact(q1.get_mpz_t(),temp.get_mpz_t(),q.get_mpz_t());
        if(q1<=0) return 3;
        denominator.advance(digit);
        temp=2*p1;
        if(mpz_divisible_p(temp.get_mpz_t(),q1.get_mpz_t())) ++center_hits;
        block=(block*q1)%n;
        norms.push_back(q1);
        p=p1; q=q1;
        ++checked;
        if(norms.size()==256 || checked==limit) {
            mpz_gcd(g.get_mpz_t(),block.get_mpz_t(),n.get_mpz_t());
            if(g!=1) {
                for(size_t j=0;j<norms.size();++j) {
                    mpz_gcd(g.get_mpz_t(),n.get_mpz_t(),norms[j].get_mpz_t());
                    if(g>1 && g<n) {
                        found=g;
                        isolated_at=checked-norms.size()+j+1;
                        break;
                    }
                }
            }
            product=product*block%n;
            norms.clear(); block=1;
        }
    }
    mpz_gcd(g.get_mpz_t(),n.get_mpz_t(),product.get_mpz_t());
    std::cout<<"{\"m\":"<<m<<",\"checked\":"<<checked<<",\"factor\":\""<<found
             <<"\",\"factor_position\":"<<isolated_at<<",\"center_hits\":"<<center_hits
             <<",\"product_mod_n\":\""<<product<<"\",\"product_gcd\":\""<<g
             <<"\",\"final_p\":\""<<p<<"\",\"final_q\":\""<<q
             <<"\",\"denominator_lower_mantissa\":\""<<denominator.lo
             <<"\",\"denominator_upper_mantissa\":\""<<denominator.hi
             <<"\",\"binary_shift\":"<<denominator.shift<<"}\n";
}
