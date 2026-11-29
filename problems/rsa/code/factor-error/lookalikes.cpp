#include <gmpxx.h>
#include <iostream>
#include <string>

int main() {
    mpz_class target, modulus;
    if (!(std::cin >> target >> modulus)) return 2;
    int cell;
    mpz_class center;
    while (std::cin >> cell >> center) {
        mpz_class p, inverse, q;
        mpz_nextprime(p.get_mpz_t(), center.get_mpz_t());
        if (!mpz_invert(inverse.get_mpz_t(),p.get_mpz_t(),modulus.get_mpz_t())) return 3;
        mpz_class quotient=target/p;
        mpz_class residue=(target*inverse-quotient)%modulus;
        if(residue<0) residue+=modulus;
        q=quotient+residue;
        while (!mpz_probab_prime_p(q.get_mpz_t(), 30)) q+=modulus;
        std::cout << cell << ' ' << p.get_str(16) << ' ' << q.get_str(16) << '\n';
    }
}
