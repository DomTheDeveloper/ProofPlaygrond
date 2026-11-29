// Certify an odd integer using Dirichlet GRH and Lamzouri-Li-Soundararajan,
// Theorem 1.1(2). All Euler-Jacobi liars of an odd composite form a proper subgroup.
#include <gmpxx.h>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

int main() {
    try {
        mpz_class n;
        if (!(std::cin >> n) || n < 3000 || mpz_even_p(n.get_mpz_t()))
            throw std::invalid_argument("expected an odd integer >= 3000 on stdin");
        const unsigned long bits = mpz_sizeinbase(n.get_mpz_t(), 2);
        if (bits > (std::numeric_limits<unsigned long>::max()-9)/7)
            throw std::length_error("bit count overflow");
        const unsigned long log_upper = (7*bits+9)/10; // log(2) < 7/10
        if (log_upper > (std::numeric_limits<unsigned long>::max()-1)/log_upper)
            throw std::length_error("sieve size overflow");
        const unsigned long bound = log_upper*log_upper;
        std::vector<bool> prime(bound+1,true);
        for (unsigned long i=2; i<=bound/i; ++i) {
            if (!prime[i]) continue;
            for (unsigned long j=i*i; j<=bound; ) {
                prime[j]=false;
                if (bound-j<i) break;
                j+=i;
            }
        }
        const auto start=std::chrono::steady_clock::now();
        const mpz_class exp=(n-1)/2, minus_one=n-1;
        mpz_class power, base;
        unsigned long tested=0, witness=0;
        for (unsigned long p=2; p<=bound; ++p) {
            if (!prime[p]) continue;
            base=p;
            const int j=mpz_jacobi(base.get_mpz_t(),n.get_mpz_t());
            ++tested;
            if (j==0) {witness=p;break;}
            mpz_powm(power.get_mpz_t(),base.get_mpz_t(),exp.get_mpz_t(),n.get_mpz_t());
            if ((j==1 && power!=1) || (j==-1 && power!=minus_one)) {witness=p;break;}
        }
        const double secs=std::chrono::duration<double>(
            std::chrono::steady_clock::now()-start).count();
        std::cout << "{\"n\":\"" << n << "\",\"base_limit\":" << bound
                  << ",\"primes_tested\":" << tested << ",\"composite_witness\":" << witness
                  << ",\"seconds\":" << std::setprecision(8) << secs << "}\n";
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 2;}
}
