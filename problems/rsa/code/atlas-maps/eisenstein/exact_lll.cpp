// Fixed-rank LLL over Z with exact GMP rational Gram-Schmidt updates.
// Input per request: rank followed by rank^2 row entries; output: one reduced basis.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using Z = mpz_class;
using Q = mpq_class;
using Matrix = std::vector<std::vector<Z>>;

Z dot(const std::vector<Z>& a, const std::vector<Z>& b) {
    Z result = 0;
    for (size_t j = 0; j < a.size(); ++j)
        mpz_addmul(result.get_mpz_t(), a[j].get_mpz_t(), b[j].get_mpz_t());
    return result;
}

Z nearest(const Q& x) {
    Z num = x.get_num() * 2 + x.get_den(), den = 2 * x.get_den(), q;
    mpz_fdiv_q(q.get_mpz_t(), num.get_mpz_t(), den.get_mpz_t());
    return q;
}

void reduce(Matrix& b) {
    const int n = static_cast<int>(b.size());
    std::vector<std::vector<Q>> mu(n, std::vector<Q>(n));
    std::vector<Q> lengths(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            Q g = dot(b[i], b[j]);
            for (int k = 0; k < j; ++k)
                g -= mu[i][k] * mu[j][k] * lengths[k];
            if (i == j) {
                if (g <= 0) throw std::runtime_error("linearly dependent basis");
                lengths[i] = g;
            } else {
                mu[i][j] = g / lengths[j];
            }
        }
    }
    const Q delta(3,4), half(1,2);
    for (int k = 1; k < n;) {
        for (int j = k - 1; j >= 0; --j) {
            if (abs(mu[k][j]) <= half) continue;
            const Z h = nearest(mu[k][j]);
            for (int t = 0; t < n; ++t)
                mpz_submul(b[k][t].get_mpz_t(), h.get_mpz_t(), b[j][t].get_mpz_t());
            for (int t = 0; t < j; ++t) mu[k][t] -= h * mu[j][t];
            mu[k][j] -= h;
        }
        const Q u = mu[k][k-1];
        if (lengths[k] >= (delta-u*u) * lengths[k-1]) {
            ++k;
            continue;
        }
        const Q g = lengths[k] + u*u*lengths[k-1];
        const Q h = u * lengths[k-1] / g;
        lengths[k] = lengths[k-1] * lengths[k] / g;
        lengths[k-1] = g;
        for (int j = 0; j < k-1; ++j) std::swap(mu[k][j],mu[k-1][j]);
        mu[k][k-1] = h;
        for (int i = k+1; i < n; ++i) {
            const Q old = mu[i][k];
            mu[i][k] = mu[i][k-1] - u*old;
            mu[i][k-1] = old + h*mu[i][k];
        }
        std::swap(b[k],b[k-1]);
        if (k > 1) --k;
    }
}

int main() {
    std::ios_base::sync_with_stdio(false);
    int n;
    while (std::cin >> n) {
        if (n < 1) return 1;
        Matrix b(n,std::vector<Z>(n));
        for (auto& row : b) for (auto& x : row) if (!(std::cin>>x)) return 2;
        reduce(b);
        for (const auto& row : b) for (const auto& x : row) std::cout<<x<<' ';
        std::cout<<'\n'<<std::flush;
    }
}
