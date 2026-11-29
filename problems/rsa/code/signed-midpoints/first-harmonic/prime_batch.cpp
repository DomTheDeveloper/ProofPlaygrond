#include <gmpxx.h>
#include <iostream>
#include <string>

// Each line is a public reproducibility seed for the generator. Computational
// experiments use probable primes, with separate primality checks on successes.
int main() {
    std::string line;
    while (std::getline(std::cin,line)) {
        if (line.empty()) continue;
        mpz_class start(line,16), p;
        mpz_nextprime(p.get_mpz_t(),start.get_mpz_t());
        if (mpz_probab_prime_p(p.get_mpz_t(),40)==0) return 1;
        std::cout << p.get_str(16) << '\n';
    }
}
