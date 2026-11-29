// Complete multiplicativity fills all odd composite character values from earlier entries.
#pragma once
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <vector>

class CharacterSieve {
    using Word = unsigned long;
    static constexpr std::int8_t unknown = 2;
    mpz_class disc_;
    Word limit_;
    int at_two_;
    std::vector<std::int8_t> odd_{1};
    std::vector<Word> primes_;
public:
    CharacterSieve(const char* decimal, Word limit)
        : disc_(decimal, 10), limit_(limit), at_two_(mpz_kronecker_ui(disc_.get_mpz_t(), 2)) {
        if (!limit || limit > (Word(1)<<27)) throw std::invalid_argument("sieve size");
        odd_.reserve(limit);
        const Word last = 2*limit-1;
        Word root = 1;
        while ((root+1)*(root+1) <= last) ++root;
        std::vector<bool> composite(root+1);
        for (Word p = 3; p <= root; p += 2) {
            if (composite[p]) continue;
            primes_.push_back(p);
            for (Word j = p*p; j <= root; j += 2*p) composite[j] = true;
        }
    }
    const mpz_class& disc() const { return disc_; }

    bool fill(Word end) {
        // [begin,end) has odd denominators at most 2*floor(end/2)-1.
        // For an odd conductor, an even last denominator may have smaller odd part.
        Word need = end/2;
        if (need > limit_) return false;
        while (odd_.size() < need) {
            Word old = odd_.size();
            Word size = std::min(need, 2*old);
            Word first = 2*old+1, last = 2*size-1;
            odd_.resize(size, unknown);
            for (Word p : primes_) {
                if (p*p > last) break;
                Word multiple = std::max(p*p, ((first+p-1)/p)*p);
                if (!(multiple & 1)) multiple += p;
                const int factor = odd_[p/2];
                for (Word k = multiple/p, j = multiple; j <= last; k += 2, j += 2*p)
                    odd_[j/2] = static_cast<std::int8_t>(factor * odd_[k/2]);
            }
            for (Word i = old; i < size; ++i)
                if (odd_[i] == unknown)
                    odd_[i] = static_cast<std::int8_t>(mpz_kronecker_ui(disc_.get_mpz_t(), 2*i+1));
        }
        return true;
    }
    int odd_value(Word n) const { return odd_[n/2]; }
    int value(Word n) const {
        if (!n) return mpz_kronecker_ui(disc_.get_mpz_t(), 0);
        if (n & 1) return odd_value(n);
        int sign = 1;
        do {
            n /= 2;
            sign *= at_two_;
        } while (!(n & 1));
        return sign * odd_value(n);
    }
};
