// Build: c++ -O3 -std=c++17 -fPIC -shared moments.cpp -lgmp -o moments.so
// lval_moments returns 0 on success, 1 for invalid input, 2 for a short
// output buffer and 3 if a C++ allocation fails. The upper bound is exclusive.
#include <gmpxx.h>
#include "character_sieve.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <new>
#include <string>
#include <vector>

namespace {
using Moments = std::vector<mpz_class>;

// For an even discriminant, every even denominator has zero character.
template <class Visitor>
void visit_characters(const mpz_class& disc, unsigned long begin, unsigned long end,
                      Visitor visit, CharacterSieve* sieve) {
    const bool skip_even = mpz_divisible_2exp_p(disc.get_mpz_t(), 2) != 0;
    const unsigned long step = skip_even ? 2 : 1;
    if (begin >= end) return;
    unsigned long n = begin;
    if (skip_even && n % 2 == 0) ++n;
    if (sieve) {
        while (n < end) {
            int character = skip_even ? sieve->odd_value(n) : sieve->value(n);
            if (character) visit(n, character);
            if (end - n <= step) break;
            n += step;
        }
        return;
    }
    while (n < end) {
        const int character = mpz_kronecker_ui(disc.get_mpz_t(), n);
        if (character) visit(n, character);
        if (end - n <= step) break;
        n += step;
    }
}

void gmp_moments(const mpz_class& disc, unsigned long begin, unsigned long end,
                 unsigned degree, Moments& totals, CharacterSieve* sieve) {
    mpz_class signed_power;
    visit_characters(disc, begin, end, [&](unsigned long n, int character) {
        const unsigned long offset = n - begin;
        mpz_set_si(signed_power.get_mpz_t(), character);
        for (unsigned k = 0; k <= degree; ++k) {
            mpz_add(totals[k].get_mpz_t(), totals[k].get_mpz_t(), signed_power.get_mpz_t());
            if (k < degree) mpz_mul_ui(signed_power.get_mpz_t(), signed_power.get_mpz_t(), offset);
        }
    }, sieve);
}

#if defined(__SIZEOF_INT128__)
constexpr unsigned native_max_degree = 16;
using Wide = __int128;
using UnsignedWide = unsigned __int128;

void set_wide(mpz_class& dest, Wide x) {
    const UnsignedWide magnitude = static_cast<UnsignedWide>(x < 0 ? -x : x);
    const std::uint64_t words[] = {
        static_cast<std::uint64_t>(magnitude),
        static_cast<std::uint64_t>(magnitude >> 64)
    };
    mpz_import(dest.get_mpz_t(), 2, -1, sizeof(words[0]), 0, 0, words);
    if (x < 0) mpz_neg(dest.get_mpz_t(), dest.get_mpz_t());
}

void native_moments(const mpz_class& disc, unsigned long begin, unsigned long end,
                    unsigned degree, Moments& totals, CharacterSieve* sieve) {
    // On a subinterval of width H, every absolute moment is at most H^(degree+1).
    const unsigned chunk_bits = std::min(24u, 124u / (degree + 1));
    const unsigned long chunk_limit = 1UL << chunk_bits;
    unsigned long choose[native_max_degree+1][native_max_degree+1] = {};
    for (unsigned k = 0; k <= degree; ++k) {
        choose[k][0] = choose[k][k] = 1;
        for (unsigned j = 1; j < k; ++j) choose[k][j] = choose[k-1][j-1] + choose[k-1][j];
    }

    Moments local(degree+1);
    mpz_class translated;
    for (unsigned long start = begin; start < end;) {
        const unsigned long width = std::min(chunk_limit, end - start);
        std::array<Wide, native_max_degree+1> sums{};
        visit_characters(disc, start, start + width, [&](unsigned long n, int character) {
            Wide signed_power = character;
            const unsigned long local_x = n - start;
            for (unsigned k = 0; k <= degree; ++k) {
                sums[k] += signed_power;
                if (k < degree) signed_power *= local_x;
            }
        }, sieve);
        for (unsigned k = 0; k <= degree; ++k) set_wide(local[k], sums[k]);
        const unsigned long shift = start - begin;
        for (unsigned k = 0; k <= degree; ++k) {
            if (shift == 0) {
                mpz_set(totals[k].get_mpz_t(), local[k].get_mpz_t());
                continue;
            }
            // Evaluate sum_j binomial(k,j) shift^(k-j) local[j] by Horner's rule.
            mpz_set(translated.get_mpz_t(), local[0].get_mpz_t());
            for (unsigned j = 1; j <= k; ++j) {
                mpz_mul_ui(translated.get_mpz_t(), translated.get_mpz_t(), shift);
                mpz_addmul_ui(translated.get_mpz_t(), local[j].get_mpz_t(), choose[k][j]);
            }
            mpz_add(totals[k].get_mpz_t(), totals[k].get_mpz_t(), translated.get_mpz_t());
        }
        start += width;
    }
}
#endif
}  // namespace

namespace {
int calculate_moments(const mpz_class& disc, unsigned long begin, unsigned long end,
                      unsigned degree, char* out, std::size_t out_size, CharacterSieve* sieve) {
    if (!out || end < begin || degree == std::numeric_limits<unsigned>::max()) return 1;
    if (out_size == 0 || (out_size - 1) / 2 < degree) return 2;
    Moments totals(static_cast<std::size_t>(degree) + 1);
    if (sieve && !sieve->fill(end)) sieve = nullptr;
#if defined(__SIZEOF_INT128__)
    if (degree <= native_max_degree) native_moments(disc, begin, end, degree, totals, sieve);
    else
#endif
        gmp_moments(disc, begin, end, degree, totals, sieve);

    std::string result;
    for (const auto& sum : totals) {
        if (!result.empty()) result.push_back(' ');
        result += sum.get_str();
    }
    if (result.size() >= out_size) return 2;
    std::memcpy(out, result.c_str(), result.size() + 1);
    return 0;
}
} // namespace

extern "C" int lval_moments(const char* decimal_discriminant, unsigned long begin,
                            unsigned long end, unsigned degree, char* out, std::size_t out_size) {
    if (!decimal_discriminant) return 1;
    try {
        mpz_class disc;
        if (mpz_set_str(disc.get_mpz_t(), decimal_discriminant, 10) != 0) return 1;
        return calculate_moments(disc, begin, end, degree, out, out_size, nullptr);
    } catch (...) { return 3; }
}

extern "C" void* lval_sieve_new(const char* decimal, unsigned long limit) {
    if (!decimal) return nullptr;
    try { return new CharacterSieve(decimal, limit); } catch (...) { return nullptr; }
}
extern "C" void lval_sieve_free(void* state) {
    delete static_cast<CharacterSieve*>(state);
}
extern "C" int lval_sieved_moments(void* state, unsigned long begin, unsigned long end,
                                  unsigned degree, char* out, std::size_t out_size) {
    if (!state) return 1;
    try {
        auto* sieve = static_cast<CharacterSieve*>(state);
        return calculate_moments(sieve->disc(), begin, end, degree, out, out_size, sieve);
    } catch (...) { return 3; }
}
