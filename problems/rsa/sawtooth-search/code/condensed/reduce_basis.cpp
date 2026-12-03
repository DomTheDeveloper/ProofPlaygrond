// Fraction-free LLL for the full-rank square integer bases in lattice_window.py.
// Read a decimal dimension followed by hex entries. Emit the first reduced row.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>

using Integer = mpz_class;
using Row = std::vector<Integer>;
using Matrix = std::vector<Row>;

Integer exact_quotient(const Integer &a, const Integer &b) {
    Integer out;
    mpz_divexact(out.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return out;
}

Integer nearest_integer(const Integer &a, const Integer &b) {
    Integer result, numerator = 2*a + b, denominator = 2*b;
    mpz_fdiv_q(result.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    return result;
}

bool reduce(Matrix &basis) {
    int n = static_cast<int>(basis.size());
    Matrix gram(n, Row(n)), coefficients(n, Row(n));
    Row minor(n + 1);
    minor[0] = 1;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            for (int t = 0; t < n; ++t) gram[i][j] += basis[i][t] * basis[j][t];
        }
    }
    // Bareiss elimination gives the leading minors and scaled Gram-Schmidt data.
    for (int j = 0; j < n; ++j) {
        minor[j+1] = gram[j][j];
        if (minor[j+1] <= 0) return false;
        for (int i = j+1; i < n; ++i) coefficients[i][j] = gram[i][j];
        for (int r = j+1; r < n; ++r) {
            for (int s = j+1; s < n; ++s) {
                gram[r][s] = exact_quotient(minor[j+1]*gram[r][s] - gram[r][j]*gram[s][j],
                                            minor[j]);
            }
        }
    }
    int k = 1;
    while (k < n) {
        for (int j = k-1; j >= 0; --j) {
            Integer q = nearest_integer(coefficients[k][j], minor[j+1]);
            if (q == 0) continue;
            for (int t = 0; t < n; ++t) basis[k][t] -= q * basis[j][t];
            for (int t = 0; t < j; ++t) coefficients[k][t] -= q * coefficients[j][t];
            coefficients[k][j] -= q * minor[j+1];
        }
        Integer mu = coefficients[k][k-1];
        Integer cross = minor[k-1]*minor[k+1] + mu*mu;
        if (4*cross >= 3*minor[k]*minor[k]) {
            ++k;
            continue;
        }
        std::swap(basis[k-1], basis[k]);
        for (int j = 0; j < k-1; ++j) std::swap(coefficients[k-1][j], coefficients[k][j]);
        for (int i = k+1; i < n; ++i) {
            Integer left = coefficients[i][k-1], right = coefficients[i][k];
            coefficients[i][k-1] = exact_quotient(minor[k-1]*right + mu*left, minor[k]);
            coefficients[i][k] = exact_quotient(minor[k+1]*left - mu*right, minor[k]);
        }
        minor[k] = exact_quotient(cross, minor[k]);
        k = std::max(k-1, 1);
    }
    return true;
}

int main() {
    int dimension;
    if (!(std::cin >> dimension) || dimension < 1) return 1;
    Matrix basis(dimension, Row(dimension));
    std::cin >> std::hex;
    for (auto &row : basis) {
        for (auto &value : row) if (!(std::cin >> value)) return 1;
    }
    if (!reduce(basis)) return 1;
    for (const auto &value : basis.front()) std::cout << value.get_str(16) << '\n';
}
