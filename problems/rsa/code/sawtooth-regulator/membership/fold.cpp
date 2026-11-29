#include <gmpxx.h>
#include <iostream>
#include <string>

using Z = mpz_class;

Z residue(const Z& input, const Z& modulus) {
    Z value;
    mpz_mod(value.get_mpz_t(), input.get_mpz_t(), modulus.get_mpz_t());
    return value;
}

int main() {
    std::string line;
    while(std::cin >> line) {
        Z n(line,16);
        if(n<9 || mpz_even_p(n.get_mpz_t())) return 2;
        const auto bits = mpz_sizeinbase(n.get_mpz_t(),2);
        if(bits%2) return 3;
        Z floor,cut;
        mpz_sqrt(floor.get_mpz_t(),n.get_mpz_t());
        const Z hi=(Z(1)<<(bits/2))-1;
        const Z target=(floor+1)*hi;
        mpz_sqrt(cut.get_mpz_t(),target.get_mpz_t());
        if(mpz_even_p(cut.get_mpz_t())) --cut;
        // Fourier transform of (1-X)^(N-1) in Z/N[X]/(X^4-1).
        const Z half=(n-1)/2, two=2, four=4;
        Z power, inv4;
        mpz_powm(power.get_mpz_t(),two.get_mpz_t(),half.get_mpz_t(),n.get_mpz_t());
        if(!mpz_invert(inv4.get_mpz_t(),four.get_mpz_t(),n.get_mpz_t())) return 4;
        const int phase=(mpz_fdiv_ui(half.get_mpz_t(),4)+mpz_fdiv_ui(cut.get_mpz_t(),4))%4;
        const int cosine[] = {1,0,-1,0};
        const Z full=residue(power*power,n);
        const Z r4=residue((-full + 2*power*cosine[phase])*inv4,n);
        const Z r2=residue(-full*(2*inv4),n);
        Z delta=r4-1, divisor;
        mpz_gcd(divisor.get_mpz_t(),delta.get_mpz_t(),n.get_mpz_t());
        std::cout << cut.get_str(16) << ' ' << mpz_odd_p(r2.get_mpz_t())
                  << ' ' << mpz_odd_p(r4.get_mpz_t()) << ' '
                  << (divisor==1 || divisor==n ? "0" : divisor.get_str(16)) << '\n';
    }
}
