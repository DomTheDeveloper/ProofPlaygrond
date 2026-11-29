#include <gmpxx.h>
#include <iostream>
#include <string>
mpz_class sample_prime(gmp_randclass& rng, int bits) {
    for (;;) {
        mpz_class x = rng.get_z_bits(bits);
        mpz_setbit(x.get_mpz_t(), bits-1);
        mpz_setbit(x.get_mpz_t(), 0);
        if (mpz_probab_prime_p(x.get_mpz_t(), 30)) return x;
    }
}
int main(int argc, char** argv) {
    if (argc!=4) return 2;
    int bits = std::stoi(argv[1]), count=std::stoi(argv[2]);
    gmp_randclass rng(gmp_randinit_mt);
    rng.seed(std::stoul(argv[3]));
    while (count) {
        mpz_class p=sample_prime(rng,bits), q=sample_prime(rng,bits), n=p*q;
        if(p==q || mpz_sizeinbase(n.get_mpz_t(),2)!=2*bits) continue;
        if(p>q) swap(p,q);
        std::cout << n.get_str(16) << ' ' << p.get_str(16) << '\n';
        --count;
    }
}
