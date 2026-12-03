// Reproduce the finite interval certificate for the one published RSA-280 modulus.
// Build with g++ -O3 -std=c++17 verify_rsa280_window.cpp -lgmpxx -lgmp -o verify_window
#include <gmpxx.h>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr std::uint64_t width = std::uint64_t{1} << 36;


struct Local {
    unsigned prime;
    std::vector<unsigned char> allowed;
};

unsigned inverse(unsigned x, unsigned prime) {
    unsigned power = prime - 2, answer = 1;
    while (power) {
        if (power % 2) answer = answer * x % prime;
        x = x * x % prime;
        power /= 2;
    }
    return answer;
}

bool is_prime(unsigned n) {
    for (unsigned d=2; d*d<=n; ++d)
        if (n % d == 0) return false;
    return n > 1;
}

// The equation a^2-N = b^2 is equivalent to (a+b)(a-b)=N.
// At each odd prime we enumerate the local image (u+N/u)/2.
Local filter(unsigned ell, const mpz_class& n, const mpz_class& first, unsigned stride) {
    unsigned nr = mpz_fdiv_ui(n.get_mpz_t(), ell);
    if (nr == 0) throw std::runtime_error("unexpected zero residue");
    unsigned start = mpz_fdiv_ui(first.get_mpz_t(), ell);
    std::vector<unsigned char> centers(ell), indices(ell);
    for (unsigned u=1; u<ell; ++u) {
        unsigned center = ((u + nr * inverse(u,ell)) % ell) * ((ell+1)/2) % ell;
        centers[center]=1;
    }
    for (unsigned i=0; i<ell; ++i) indices[i]=centers[(start+stride*i)%ell];
    return {ell, std::move(indices)};
}

mpz_class ceil_sqrt(const mpz_class& x) {
    mpz_class y;
    mpz_sqrt(y.get_mpz_t(),x.get_mpz_t());
    return y*y == x ? y : y+1;
}
}

int main(int argc, char** argv) {
    bool all_centers = argc == 2 && std::string(argv[1]) == "--all-centers";
    if (argc != 1 && !all_centers) {
        std::cerr << "usage: verify_window [--all-centers]\n";
        return 2;
    }
    const unsigned stride = all_centers ? 1 : 18;
    const mpz_class n("1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789");
    auto start=std::chrono::steady_clock::now();
    const mpz_class a0=ceil_sqrt(n);
    // C=4N+1-4a=9 (mod 72) is equivalent to a=N-2 (mod 18).
    const mpz_class shift=n-2-a0;
    const unsigned offset=all_centers ? 0 : mpz_fdiv_ui(shift.get_mpz_t(),stride);
    const mpz_class first=a0+offset;
    const std::uint64_t size=(width-1-offset)/stride+1;
    std::vector<Local> filters;
    for (unsigned ell=5; ell<=647; ++ell)
        if (is_prime(ell)) filters.push_back(filter(ell,n,first,stride));
    constexpr unsigned base_prime_count=6;
    unsigned period=1;
    for (unsigned j=0; j<base_prime_count; ++j) period *= filters[j].prime;
    std::vector<unsigned char> wheel(period,1);
    for (unsigned j=0; j<base_prime_count; ++j) {
        const auto& local=filters[j];
        for (unsigned bad=0; bad<local.prime; ++bad)
            if (!local.allowed[bad])
                for (unsigned i=bad; i<period; i+=local.prime) wheel[i]=0;
    }
    std::vector<std::uint64_t> passed(filters.size());
    for (unsigned residue=0; residue<period; ++residue) {
        if (!wheel[residue]) continue;
        for (std::uint64_t i=residue; i<size; i+=period) {
            ++passed[base_prime_count-1];
            for (unsigned j=base_prime_count; j<filters.size(); ++j) {
                const auto& local=filters[j];
                if (!local.allowed[i%local.prime]) break;
                ++passed[j];
            }
        }
    }
    std::cout << "initial midpoint stride " << stride << "\nmidpoints " << width << "\nprogression positions " << size
              << "\nfirst offset " << offset << "\nwheel period " << period
              << "\ntotal local primes " << filters.size() << '\n';
    for (unsigned j=base_prime_count-1; j<filters.size(); ++j) {
        std::cout << "through " << filters[j].prime << " survivors " << passed[j] << '\n';
        if (!passed[j]) break;
    }
    if ((!all_centers && passed[5] != 68863381) || passed.back() != 0) return 1;
    const mpz_class end=a0+width;
    const mpz_class gap=2*ceil_sqrt(end*end-n);
    std::cout << "all primes survivors " << passed.back() << "\ngap lower " << gap << '\n';
    std::cout << "seconds " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
