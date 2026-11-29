// Exact linear elimination order for the reduced, nonzero wire graph.
// Input is n <= 24 followed by the symmetric n by n matrix of wire multiplicities.
// Output includes independently optimized maxima for update size and stored cut size.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Count = std::uint16_t;
using Mask = std::uint32_t;

int main() {
    int n;
    if (!(std::cin >> n) || n < 1 || n > 24) {
        throw std::runtime_error("Expected a graph of 1 to 24 groups");
    }
    std::vector<std::vector<int>> weight(n, std::vector<int>(n));
    std::vector<int> degree(n);
    int total = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (!(std::cin >> weight[i][j]) || weight[i][j] < 0 || weight[i][j] > 32767 ||
                (i == j && weight[i][j]) || (j < i && weight[i][j] != weight[j][i])) {
                throw std::runtime_error("Invalid wire weights");
            }
            degree[i] += weight[i][j];
            if (i < j) total += weight[i][j];
        }
    }
    if (total >= std::numeric_limits<Count>::max()) {
        throw std::runtime_error("Weight exceeds the exact counter range");
    }
    const Mask states = Mask{1} << n;
    const int half = n/2;
    const Mask low_size = Mask{1} << half, high_size = Mask{1} << (n-half);
    std::vector<std::vector<Count>> low(n, std::vector<Count>(low_size));
    std::vector<std::vector<Count>> high(n, std::vector<Count>(high_size));
    for (int i = 0; i < n; ++i) {
        for (Mask s=1; s<low_size; ++s) low[i][s] = low[i][s&(s-1)] + weight[i][std::countr_zero(s)];
        for (Mask s=1; s<high_size; ++s) high[i][s] = high[i][s&(s-1)] + weight[i][half+std::countr_zero(s)];
    }
    std::vector<Count> cut(states), work(states), space(states);
    std::vector<std::uint8_t> last(states);
    for (Mask subset=1; subset<states; ++subset) {
        const int v = std::countr_zero(subset);
        const Mask prev = subset & (subset-1);
        const int incident = low[v][prev & (low_size-1)] + high[v][prev >> half];
        cut[subset] = cut[prev] + degree[v] - 2*incident;
        Count best_work = total, best_space = total;
        int best_v = v;
        for (Mask members=subset; members; members &= members-1) {
            const int j = std::countr_zero(members);
            const Mask pred = subset ^ (Mask{1} << j);
            const Count update = (cut[pred] + cut[subset] + degree[j])/2;
            const Count candidate = std::max(work[pred], update);
            if (candidate < best_work) {
                best_work = candidate;
                best_v = j;
            }
            best_space = std::min(best_space, std::max(space[pred], cut[subset]));
        }
        work[subset] = best_work;
        space[subset] = best_space;
        last[subset] = best_v;
    }
    std::vector<int> order;
    for (Mask s=states-1; s; s ^= Mask{1} << last[s]) order.push_back(last[s]);
    std::reverse(order.begin(), order.end());
    std::cout << "groups " << n << "\nsubsets " << states << "\nwork " << work.back()
              << "\nspace " << space.back() << "\norder";
    for (const int v : order) std::cout << ' ' << v;
    std::cout << '\n';
}
