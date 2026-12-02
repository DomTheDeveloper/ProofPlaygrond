// Bounded verification of reversible prime multiplication.
// Public byline: Dom the Developer.
// Widths 2..10 only. This constructs an explicit answer table from known pairs.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <sys/resource.h>
#include <vector>

using Word = std::uint32_t;
using Clock = std::chrono::steady_clock;

static void require(bool value, const char* message) {
    if (!value) throw std::runtime_error(message);
}
static std::uint64_t elapsed_ns(Clock::time_point start) {
    return static_cast<std::uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count());
}
static bool prime_by_division(Word p) {
    if (p < 2) return false;
    for (Word d = 2; d <= p / d; ++d)
        if (p % d == 0) return false;
    return true;
}
template <class T> static std::uint64_t bytes(const std::vector<T>& values) {
    return static_cast<std::uint64_t>(values.capacity()) * sizeof(T);
}
struct Pair { Word p, q, product, packed; };
struct Edge { Word root, leaf; };

int main(int argc, char** argv) {
    try {
        require(argc == 2, "Usage: verify_graph WIDTH (integer 2..10)");
        const std::string arg(argv[1]);
        std::size_t consumed = 0;
        const int n = std::stoi(arg, &consumed);
        require(consumed == arg.size() && n >= 2 && n <= 10,
                "Only bounded widths 2..10 are supported");
        const Word base = Word{1} << n;
        const Word words = base * base;

        // Setup consists solely of enumerating the known prime alphabet.
        auto start = Clock::now();
        std::vector<std::uint8_t> prime_mask(base, 1);
        prime_mask[0] = prime_mask[1] = 0;
        for (Word p = 2; p <= (base - 1) / p; ++p)
            if (prime_mask[p])
                for (Word k = p * p; k < base; k += p) prime_mask[k] = 0;
        std::vector<Word> primes;
        for (Word p = 2; p < base; ++p) if (prime_mask[p]) primes.push_back(p);
        const std::uint64_t setup_ns = elapsed_ns(start);
        const std::size_t expected_pairs = primes.size() * (primes.size() - 1) / 2;

        // Build includes allocation, pair enumeration, graph completion,
        // parity adjustment, and constructing the complete inverse table.
        start = Clock::now();
        std::vector<Word> required(words, words);
        std::vector<Word> permutation(words);
        std::vector<Word> inverse(words, words);
        std::vector<std::uint8_t> image(words, 0);
        std::vector<Pair> pairs;
        std::vector<Edge> leaf_edges;
        pairs.reserve(expected_pairs);
        leaf_edges.reserve(2 * expected_pairs);
        std::iota(permutation.begin(), permutation.end(), Word{0});
        for (std::size_t i = 0; i < primes.size(); ++i) {
            const Word p = primes[i];
            for (std::size_t j = 0; j < i; ++j) {
                const Word q = primes[j];
                const Word packed = base * p + q;
                const Word product = p * q;
                require(product < packed && packed < words, "decreasing edge failed");
                require(required[packed] == words && !image[product], "injectivity failed");
                required[packed] = product;
                permutation[packed] = product;
                image[product] = 1;
                pairs.push_back({p, q, product, packed});
                leaf_edges.push_back({product, p});
                leaf_edges.push_back({product, q});
            }
        }
        std::uint64_t overlap = 0, chains = 0, longest_chain = 0, covered = 0;
        for (Word head = 0; head < words; ++head) {
            if (required[head] == words) continue;
            if (image[head]) { ++overlap; continue; }
            ++chains;
            Word current = head;
            std::uint64_t length = 0;
            while (required[current] != words) {
                const Word next = required[current];
                require(next < current, "chain did not decrease");
                current = next;
                ++length;
            }
            require(image[current], "chain tail is not an image");
            permutation[current] = head;
            covered += length;
            longest_chain = std::max(longest_chain, length);
        }
        require(covered == expected_pairs, "chain coverage failed");
        // A closed chain with k required edges has parity k mod 2.
        // Inputs 0 and 1 are outside the promised multiplication domain.
        const bool parity_correction = (expected_pairs % 2) != 0;
        require(required[0] == words && required[1] == words, "reserved input used");
        if (parity_correction) std::swap(permutation[0], permutation[1]);
        for (Word u = 0; u < words; ++u) {
            const Word v = permutation[u];
            require(v < words && inverse[v] == words, "permutation collision");
            inverse[v] = u;
        }
        const std::uint64_t build_ns = elapsed_ns(start);

        // Verification checks both inverse identities at every state, computes
        // parity independently by cycle decomposition, and checks every pair.
        start = Clock::now();
        for (Word u = 0; u < words; ++u) {
            require(inverse[permutation[u]] == u, "left inverse failed");
            require(permutation[inverse[u]] == u, "right inverse failed");
        }
        std::vector<std::uint8_t> visited(words, 0);
        std::uint64_t cycles = 0;
        for (Word u = 0; u < words; ++u) {
            if (visited[u]) continue;
            ++cycles;
            Word current = u;
            while (!visited[current]) {
                visited[current] = 1;
                current = permutation[current];
            }
            require(current == u, "cycle did not close at start");
        }
        require((words - cycles) % 2 == 0, "completed permutation is not even");
        require(pairs.size() == expected_pairs, "pair count failed");
        require(leaf_edges.size() == 2 * expected_pairs, "leaf edge count failed");
        for (std::size_t k = 0; k < pairs.size(); ++k) {
            const Pair pair = pairs[k];
            const Word answer = inverse[pair.product];
            const Word p = answer >> n;
            const Word q = answer & (base - 1);
            require(p == pair.p && q == pair.q && p > q, "packed recovery failed");
            require(prime_by_division(p) && prime_by_division(q), "prime check failed");
            require(p * q == pair.product, "decoded product failed");
            require(permutation[pair.packed] == pair.product, "forward promise failed");
            const Edge a = leaf_edges[2 * k], b = leaf_edges[2 * k + 1];
            require(a.root == pair.product && b.root == pair.product &&
                    a.leaf == p && b.leaf == q && a.leaf != b.leaf,
                    "exactly two distinct prime leaves failed");
        }
        const std::uint64_t verify_ns = elapsed_ns(start);

        // Hot-table microbenchmark. Every key comes from the construction.
        // Volatile reads keep one table access per query; no unknown N is solved.
        const std::uint64_t repetitions = (1000000 + pairs.size() - 1) / pairs.size();
        const std::uint64_t queries = repetitions * pairs.size();
        const volatile Word* table = inverse.data();
        std::uint64_t checksum = 0;
        start = Clock::now();
        for (std::uint64_t repeat = 0; repeat < repetitions; ++repeat) {
            for (const Pair& pair : pairs) {
                const Word answer = table[pair.product];
                checksum += (answer >> n) + (answer & (base - 1));
            }
        }
        const std::uint64_t query_ns = elapsed_ns(start);

        const std::uint64_t all_vector_bytes = bytes(prime_mask) + bytes(primes) +
            bytes(required) + bytes(permutation) + bytes(inverse) + bytes(image) +
            bytes(pairs) + bytes(leaf_edges) + bytes(visited);
        struct rusage usage {};
        require(getrusage(RUSAGE_SELF, &usage) == 0, "getrusage failed");
        // /proc's VmHWM describes the current executable's address space;
        // getrusage can also retain a pre-exec launcher high-water mark.
        std::ifstream status("/proc/self/status");
        std::string status_line;
        std::uint64_t executable_hwm_kib = 0;
        while (std::getline(status, status_line)) {
            if (status_line.rfind("VmHWM:", 0) == 0) {
                std::istringstream fields(status_line);
                std::string label, unit;
                fields >> label >> executable_hwm_kib >> unit;
                require(unit == "kB", "unexpected VmHWM units");
            }
        }
        require(executable_hwm_kib > 0, "Linux VmHWM unavailable");
        std::cout << "{\n"
            << "  \"operand_width\": " << n << ",\n"
            << "  \"abstract_data_bits\": " << 2 * n << ",\n"
            << "  \"extra_abstract_data_bits\": 0,\n"
            << "  \"primes\": " << primes.size() << ",\n"
            << "  \"strict_prime_pairs_checked\": " << pairs.size() << ",\n"
            << "  \"words_checked\": " << words << ",\n"
            << "  \"required_multiplication_edges\": " << pairs.size() << ",\n"
            << "  \"permutation_edges_including_fixed_points\": " << words << ",\n"
            << "  \"two_leaf_roots\": " << pairs.size() << ",\n"
            << "  \"two_leaf_edges\": " << leaf_edges.size() << ",\n"
            << "  \"input_output_overlap_words\": " << overlap << ",\n"
            << "  \"required_chain_count\": " << chains << ",\n"
            << "  \"longest_required_chain_edges\": " << longest_chain << ",\n"
            << "  \"parity_correction_applied\": " << (parity_correction ? "true" : "false") << ",\n"
            << "  \"setup_prime_enumeration_ns\": " << setup_ns << ",\n"
            << "  \"build_all_tables_ns\": " << build_ns << ",\n"
            << "  \"verify_all_states_and_pairs_ns\": " << verify_ns << ",\n"
            << "  \"hot_lookup_queries\": " << queries << ",\n"
            << "  \"hot_lookup_batch_ns\": " << query_ns << ",\n"
            << "  \"hot_lookup_checksum\": " << checksum << ",\n"
            << "  \"inverse_table_payload_bytes\": " << bytes(inverse) << ",\n"
            << "  \"forward_plus_inverse_payload_bytes\": " << bytes(permutation) + bytes(inverse) << ",\n"
            << "  \"two_leaf_relation_payload_bytes\": " << bytes(leaf_edges) << ",\n"
            << "  \"all_owned_vector_capacities_bytes\": " << all_vector_bytes << ",\n"
            << "  \"process_peak_rss_kib_linux\": " << usage.ru_maxrss << ",\n"
            << "  \"executable_vm_hwm_kib_linux\": " << executable_hwm_kib << ",\n"
            << "  \"all_checks_passed\": true\n"
            << "}\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "Verification failed: " << error.what() << '\n';
        return 1;
    }
}
