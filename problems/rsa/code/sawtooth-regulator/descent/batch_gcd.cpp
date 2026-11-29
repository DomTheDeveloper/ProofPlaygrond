#include <gmpxx.h>
#include <iostream>
#include <vector>

// Output gcd(x_i, product_{j!=i} x_j) at every leaf of a remainder tree.
int main() {
    std::vector<std::vector<mpz_class>> tree(1);
    mpz_class value;
    while (std::cin >> value) {
        if (value <= 1) return 1;
        tree.front().push_back(value);
    }
    if (tree.front().empty()) return 0;
    while (tree.back().size() > 1) {
        const auto &row = tree.back();
        std::vector<mpz_class> next;
        next.reserve((row.size()+1)/2);
        for (size_t i=0; i<row.size(); i+=2) {
            next.push_back(row[i]);
            if (i+1<row.size()) next.back() *= row[i+1];
        }
        tree.push_back(std::move(next));
    }
    std::vector<mpz_class> residues = tree.back();
    for (size_t level=tree.size()-1; level>0; --level) {
        const auto &children = tree[level-1];
        std::vector<mpz_class> next(children.size());
        for (size_t i=0; i<children.size(); ++i) {
            next[i] = residues[i/2] % (children[i]*children[i]);
        }
        residues = std::move(next);
    }
    for (size_t i=0; i<residues.size(); ++i) {
        const mpz_class &n = tree.front()[i];
        if (!mpz_divisible_p(residues[i].get_mpz_t(),n.get_mpz_t())) return 2;
        mpz_divexact(value.get_mpz_t(),residues[i].get_mpz_t(),n.get_mpz_t());
        mpz_gcd(value.get_mpz_t(),value.get_mpz_t(),n.get_mpz_t());
        std::cout << value << '\n';
    }
}
