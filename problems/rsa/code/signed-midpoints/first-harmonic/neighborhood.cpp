// Certify zeros of the second von Mangoldt coefficient at neighbors of one input.
// A proven-composite non-power cofactor has at least two distinct prime divisors.
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int radius = std::atoi(argv[1]);
    if (radius <= 0 || radius > 20000) return 2;
    mpz_class n;
    if (!(std::cin >> n) || n < 2*radius) return 2;
    const int limit = 100000;
    std::vector<bool> prime(limit+1, true);
    std::vector<int> divisors(2*radius+1, 0);
    for (int d=2; d<=limit; ++d) {
        if (!prime[d]) continue;
        if (d <= limit/d)
            for (int v=d*d; v<=limit; v+=d) prime[v]=false;
        const unsigned long r=mpz_fdiv_ui(n.get_mpz_t(), d);
        const int first=(radius%d+d-static_cast<int>(r))%d;
        for (int i=first; i<=2*radius; i+=d)
            if (i!=radius && divisors[i]==0) divisors[i]=d;
    }
    for (int i=0; i<=2*radius; ++i) {
        if (i==radius) continue;
        const int offset=i-radius, d=divisors[i];
        bool zero=false;
        if (d) {
            const mpz_class x=n+offset;
            const mpz_class divisor=d;
            mpz_class cofactor;
            mpz_remove(cofactor.get_mpz_t(),x.get_mpz_t(),divisor.get_mpz_t());
            if (cofactor>1 && !mpz_perfect_power_p(cofactor.get_mpz_t()))
                zero=(mpz_probab_prime_p(cofactor.get_mpz_t(),15)==0);
        }
        std::cout << offset << ' ' << d << ' ' << int(zero) << '\n';
    }
}
