// Exact Pollard-Strassen block products over Z/NZ, by Dom the Developer.
// Build: c++ -O3 -std=c++17 block_sieve.cpp -lgmpxx -lgmp -o block_sieve
// Usage: ./block_sieve N | --blocks N | --sumset N offsetsA.csv offsetsB.csv | --window N M low high residues.csv | --trace N L a b | --self-test
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstddef>
#include <iostream>
#include <fstream>
#include <cctype>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Integer = mpz_class;
using Poly = std::vector<Integer>; // coefficients in increasing degree
using Level = std::vector<Poly>;

static std::size_t checked_size(std::size_t length, std::size_t width) {
    if (length > std::numeric_limits<std::size_t>::max() / width)
        throw std::length_error("polynomial does not fit the address space");
    return length * width;
}

static Integer reduce(const Integer& value, const Integer& n) {
    Integer result;
    mpz_mod(result.get_mpz_t(), value.get_mpz_t(), n.get_mpz_t());
    return result;
}

static Integer gcd(const Integer& a, const Integer& b) {
    Integer d;
    mpz_gcd(d.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return d;
}

static Integer pack(const Poly& p, std::size_t width) {
    std::vector<unsigned char> data(checked_size(p.size(), width), 0);
    for (std::size_t i = 0; i < p.size(); ++i)
        mpz_export(data.data() + i * width, nullptr, -1, 1, 0, 0, p[i].get_mpz_t());
    Integer result;
    mpz_import(result.get_mpz_t(), data.size(), -1, 1, 0, 0, data.data());
    return result;
}

static Poly multiply(const Poly& a, const Poly& b, const Integer& n) {
    if (a.empty() || b.empty()) return {};
    const auto length = a.size() + b.size() - 1;
    Poly result(length);
    const auto overlap = std::min(a.size(), b.size());
    if (overlap <= 8) {
        for (std::size_t i = 0; i < a.size(); ++i)
            for (std::size_t j = 0; j < b.size(); ++j)
                mpz_addmul(result[i+j].get_mpz_t(), a[i].get_mpz_t(), b[j].get_mpz_t());
        for (auto& t : result) t = reduce(t, n);
        return result;
    }

    // An integer convolution coefficient is at most overlap*(n-1)^2.
    // Fixed slots larger than this upper bound keep all coefficients separate.
    std::size_t extra = 0;
    for (auto k = overlap - 1; k; k >>= 1) ++extra;
    const auto width = (2 * mpz_sizeinbase(n.get_mpz_t(), 2) + extra + 7) / 8;
    Integer product = pack(a, width) * pack(b, width);
    std::vector<unsigned char> data(checked_size(length, width), 0);
    mpz_export(data.data(), nullptr, -1, 1, 0, 0, product.get_mpz_t());
    for (std::size_t i = 0; i < length; ++i) {
        auto& t = result[i];
        mpz_import(t.get_mpz_t(), width, -1, 1, 0, 0, data.data()+i*width);
        mpz_mod(t.get_mpz_t(), t.get_mpz_t(), n.get_mpz_t());
    }
    return result;
}

static Poly prefix(const Poly& p, std::size_t n) {
    return Poly(p.begin(), p.begin() + std::min(p.size(), n));
}

// Newton doubling: if f*g=1 mod X^k, f*g*(2-f*g)=1 mod X^(2k).
// The reversed monic divisors have constant coefficient one over any modulus.
static Poly reciprocal(const Poly& f, std::size_t length, const Integer& n) {
    Poly g{1};
    while (g.size() < length) {
        const auto limit = std::min(2*g.size(), length);
        Poly error = multiply(prefix(f, limit), g, n);
        error.resize(limit);
        for (auto& t : error) if (t != 0) t = n-t;
        error[0] = reduce(error[0] + 2, n);
        g = multiply(g, error, n);
        g.resize(limit);
    }
    return g;
}

static Poly remainder(const Poly& f, const Poly& g, const Integer& n) {
    if (f.size() < g.size()) return f;
    const auto degree = g.size()-1;
    const auto qlen = f.size()-degree;
    if (degree <= 8 || qlen <= 8) {
        Poly r = f;
        for (std::size_t i = r.size(); i-- > degree;) {
            const auto c = r[i];
            for (std::size_t j = 0; j < degree; ++j)
                r[i-degree+j] = reduce(r[i-degree+j] - c*g[j], n);
        }
        r.resize(degree);
        return r;
    }

    Poly rev_g(g.rbegin(), g.rbegin()+std::min(qlen,g.size()));
    Poly high(f.rbegin(), f.rbegin()+qlen);
    Poly q = multiply(high, reciprocal(rev_g, qlen, n), n);
    q.resize(qlen);
    std::reverse(q.begin(), q.end());
    Poly qg = multiply(prefix(q, degree), prefix(g, degree), n);
    Poly r(degree);
    for (std::size_t i = 0; i < degree; ++i) r[i] = reduce(f[i]-qg[i], n);
    return r;
}

static Level combine(const Level& nodes, const Integer& n) {
    Level next;
    next.reserve((nodes.size()+1)/2);
    for (std::size_t i = 0; i+1 < nodes.size(); i += 2)
        next.push_back(multiply(nodes[i], nodes[i+1], n));
    if (nodes.size()%2) next.push_back(nodes.back());
    return next;
}

// F(X)=prod_{a in A}(X+a); evaluate at all points of B.
static std::vector<Integer> sumset_products(const std::vector<Integer>& a,
                                             const std::vector<Integer>& b,
                                             const Integer& n) {
    Level factors;
    factors.reserve(a.size());
    for (const auto& offset : a) factors.push_back({reduce(offset,n),1});
    while (factors.size() > 1) factors = combine(factors, n);
    Poly f = std::move(factors.front());
    std::vector<Level> tree(1);
    tree.front().reserve(b.size());
    for (const auto& point : b) tree.front().push_back({reduce(-point,n),1});
    while (tree.back().size()>1) tree.push_back(combine(tree.back(), n));
    Level values{remainder(f, tree.back().front(), n)};
    for (std::size_t level = tree.size()-1; level>0; --level) {
        Level children;
        children.reserve(tree[level-1].size());
        for (std::size_t j = 0; j < tree[level-1].size(); ++j)
            children.push_back(remainder(values[j/2], tree[level-1][j], n));
        values = std::move(children);
    }
    std::vector<Integer> result;
    result.reserve(b.size());
    for (const auto& v : values) result.push_back(v.front());
    return result;
}

static std::pair<std::vector<Integer>,std::vector<Integer>> block_offsets(std::size_t width) {
    std::vector<Integer> a(width), b(width);
    for (std::size_t i=0; i<width; ++i) {
        a[i] = Integer(i)+1;
        b[i] = Integer(i)*width;
    }
    return {std::move(a),std::move(b)};
}

struct Result {
    Integer small, large;
    std::size_t width, block_gcds, leaf_gcds;
};

static Result checked_pair(const Integer& n, Integer divisor, std::size_t width,
                           std::size_t columns, std::size_t leaves) {
    if (divisor<=1 || divisor>=n || n%divisor!=0) throw std::logic_error("invalid divisor");
    Integer other = n/divisor;
    if (divisor>other) divisor.swap(other);
    return {divisor, other, width, columns, leaves};
}

// If different factors divide different cells in one column, its gcd can
// equal n. A scan of that one column succeeds because every cell lies in [1,n).
static Result sieve_offsets(const Integer& n, const std::vector<Integer>& a,
                            const std::vector<Integer>& b, std::size_t width = 0) {
    if (n<2) throw std::invalid_argument("the modulus must be at least two");
    if (a.empty() || b.empty()) throw std::invalid_argument("both offset lists must be nonempty");
    const auto range_a = std::minmax_element(a.begin(), a.end());
    const auto range_b = std::minmax_element(b.begin(), b.end());
    if (*range_a.first + *range_b.first < 1 || *range_a.second + *range_b.second >= n)
        throw std::invalid_argument("every offset sum must lie between 1 and N-1");
    const auto products = sumset_products(a,b,n);
    for (std::size_t j=0; j<b.size(); ++j) {
        Integer d = gcd(products[j],n);
        if (d==1) continue;
        if (d<n) return checked_pair(n,d,width,j+1,0);
        for (std::size_t i=0; i<a.size(); ++i) {
            d = gcd(a[i]+b[j],n);
            if (d>1) return checked_pair(n,d,width,j+1,i+1);
        }
        throw std::logic_error("nonunit column contained only units");
    }
    return {0,0,width,b.size(),0};
}

static Result factor_blocks(const Integer& n) {
    if (n<4) throw std::invalid_argument("expected an integer at least four");
    if (mpz_even_p(n.get_mpz_t())) return checked_pair(n,2,0,0,0);
    Integer root;
    if (!mpz_root(root.get_mpz_t(), n.get_mpz_t(), 4)) ++root;
    if (!mpz_fits_ulong_p(root.get_mpz_t()) || root > std::numeric_limits<std::size_t>::max()/4)
        throw std::length_error("block width exceeds this machine's index range");
    const auto width = static_cast<std::size_t>(root.get_ui());
    const auto [a,b] = block_offsets(width);
    const auto r = sieve_offsets(n,a,b,width);
    if (r.small==0) throw std::domain_error("no proper factor found (prime input)");
    return r;
}

// Search only the indicated residues in the inclusive factor interval.
// The two partial boundary periods are separate from the batched full periods.
static Result sieve_window(const Integer& n, const Integer& modulus, const Integer& low,
                           const Integer& high, std::vector<Integer> residues) {
    if (modulus<=0 || low<1 || high<low || high>=n)
        throw std::invalid_argument("expected M>0 and 1 <= low <= high < N");
    for (auto& r : residues) r=reduce(r,modulus);
    std::sort(residues.begin(),residues.end());
    residues.erase(std::unique(residues.begin(),residues.end()),residues.end());
    Result result{0,0,0,0,0};
    if (residues.empty()) return result;
    const Integer first=low/modulus, last=high/modulus;
    auto inspect_period = [&](const Integer& t) {
        const Integer start=t*modulus;
        for (const auto& r : residues) {
            const Integer x=start+r;
            if (x<low || x>high) continue;
            ++result.leaf_gcds;
            Integer d=gcd(n,x);
            if (d>1) {
                result=checked_pair(n,d,result.width,result.block_gcds,result.leaf_gcds);
                return true;
            }
        }
        return false;
    };
    if (inspect_period(first) || first==last || inspect_period(last)) return result;
    const Integer K=last-first-1;
    if (K==0) return result;
    const Integer target=(K+residues.size()-1)/residues.size();
    Integer b;
    mpz_sqrt(b.get_mpz_t(),target.get_mpz_t());
    if (b*b<target) ++b;
    const Integer columns=K/b;
    if (!mpz_fits_ulong_p(b.get_mpz_t()) || !mpz_fits_ulong_p(columns.get_mpz_t()))
        throw std::length_error("window cover exceeds this machine's index range");
    const auto width=b.get_ui();
    std::vector<Integer> rows, offsets;
    rows.reserve(checked_size(residues.size(),width));
    offsets.reserve(columns.get_ui());
    for (unsigned long i=0; i<width; ++i) {
        const Integer base=modulus*i;
        for (const auto& r : residues) rows.push_back(base+r);
    }
    const Integer stride=modulus*b;
    Integer start=modulus*(first+1);
    for (unsigned long j=0; j<columns.get_ui(); ++j, start+=stride) offsets.push_back(start);
    const auto batch=sieve_offsets(n,rows,offsets,width);
    result.block_gcds=batch.block_gcds;
    result.leaf_gcds+=batch.leaf_gcds;
    result.width=width;
    if (batch.small>0) {
        result.small=batch.small;
        result.large=batch.large;
        return result;
    }
    for (Integer t=first+1+columns*b; t<last; ++t)
        if (inspect_period(t)) return result;
    return result;
}

struct SearchResult {
    Result factors;
    const char* method;
    std::size_t rounds, square_tests;
};

// A half-sum x can split an odd N only if x²-N is a square modulo the wheel.
// Each entry gives the distance to the next admissible residue, including itself.
static std::vector<unsigned> half_sum_jumps(const Integer& n) {
    constexpr unsigned modulus = 3*5*7*11;
    std::vector<bool> square(modulus, false), allowed(modulus);
    for (unsigned i=0; i<modulus; ++i) square[(i*i)%modulus] = true;
    const unsigned residue = mpz_fdiv_ui(n.get_mpz_t(),modulus);
    for (unsigned i=0; i<modulus; ++i)
        allowed[i] = square[(i*i + modulus - residue)%modulus];
    std::vector<unsigned> jumps(modulus);
    unsigned distance = modulus;
    for (unsigned i=2*modulus; i-- > 0;) {
        const unsigned j=i%modulus;
        distance = allowed[j] ? 0 : distance+1;
        if (i<modulus) jumps[j]=distance;
    }
    return jumps;
}

// A width-b round covers 1..b² and scans b new Fermat half-sums.
static SearchResult adaptive_factor(const Integer& n) {
    if (n < 4) throw std::invalid_argument("expected an integer at least four");
    if (mpz_even_p(n.get_mpz_t())) return {checked_pair(n,2,0,0,0),"even",0,0};
    Integer last, x;
    if (!mpz_root(last.get_mpz_t(), n.get_mpz_t(), 4)) ++last;
    mpz_sqrt(x.get_mpz_t(),n.get_mpz_t());
    if (x*x<n) ++x;
    Integer error = x*x-n;
    std::size_t tests=0, columns=0;
    std::vector<unsigned> jumps;
    for (std::size_t b=1, round=1; ; ++round) {
        if (b>=8 && jumps.empty()) jumps = half_sum_jumps(n);
        for (std::size_t i=0; i<b; ) {
            if (!jumps.empty()) {
                const auto residue = mpz_fdiv_ui(x.get_mpz_t(),jumps.size());
                const auto skip = std::min<std::size_t>(jumps[residue],b-i);
                if (skip) {
                    error += Integer(skip)*(2*x+skip);
                    x += skip;
                    i += skip;
                    continue;
                }
            }
            ++tests;
            ++i;
            if (mpz_perfect_square_p(error.get_mpz_t())) {
                Integer y;
                mpz_sqrt(y.get_mpz_t(),error.get_mpz_t());
                const Integer d = x-y;
                if (d>1 && d<n) return {checked_pair(n,d,b,columns,0),"fermat",round,tests};
            }
            error += 2*x+1;
            ++x;
        }
        const auto [a,offsets] = block_offsets(b);
        auto result = sieve_offsets(n,a,offsets,b);
        columns += result.block_gcds;
        if (result.small != 0) {
            result.block_gcds = columns;
            return {result,"blocks",round,tests};
        }
        if (Integer(b)>=last) throw std::domain_error("no proper factor found (prime input)");
        if (b>std::numeric_limits<std::size_t>::max()/4)
            throw std::length_error("next block exceeds this machine's index range");
        b *= 2;
        if (Integer(b)>last) b=last.get_ui();
    }
}

// If t=z+z^{-1}, compute the trace of z^k by the binary Lucas recurrence.
static Integer trace_power(const Integer& t, const Integer& k, const Integer& n) {
    Integer lo=2, hi=reduce(t,n);
    for (auto bit=mpz_sizeinbase(k.get_mpz_t(),2); bit-- > 0;) {
        Integer mid=reduce(lo*hi-t,n);
        if (mpz_tstbit(k.get_mpz_t(),bit)) {
            hi=reduce(hi*hi-2,n);
            lo.swap(mid);
        } else {
            lo=reduce(lo*lo-2,n);
            hi.swap(mid);
        }
    }
    return lo;
}

struct TraceResult {
    Integer divisor;
    const char* method;
};

// At a global identity exponent T, use its prime factors successively.
// The integer being trial-divided is bounded by m*m+m, independently of N.
static Integer trace_resolve_multiple(const Integer& n, const Integer& t, Integer T) {
    Integer current=t;
    for (Integer ell=2; ell*ell<=T; ell+=(ell==2 ? 1 : 2)) {
        while (mpz_divisible_p(T.get_mpz_t(),ell.get_mpz_t())) {
            T/=ell;
            current=trace_power(current,ell,n);
            Integer d=gcd(current-2,n);
            if (1<d && d<n) return d;
        }
    }
    if (T>1) {
        Integer d=gcd(trace_power(current,T,n)-2,n);
        if (1<d && d<n) return d;
    }
    return 0;
}

static TraceResult trace_probe(const Integer& n, const Integer& budget,
                               const Integer& a, const Integer& b) {
    if (n<4 || budget<0) throw std::invalid_argument("expected N>=4 and L>=0");
    if (mpz_even_p(n.get_mpz_t())) return {2,"even"};
    if (mpz_divisible_ui_p(n.get_mpz_t(),3)) return {3,"discriminant"};
    Integer neighbor=n+1, root;
    if (mpz_perfect_square_p(neighbor.get_mpz_t())) {
        mpz_sqrt(root.get_mpz_t(),neighbor.get_mpz_t());
        return {root-1,"square"};
    }
    // z=w/conj(w), w=a+b*sqrt(-3).
    Integer norm=reduce(a*a+3*b*b,n), d=gcd(norm,n);
    if (d==n) return {0,"retry-nonunit"};
    if (d>1) return {d,"norm-gcd"};
    Integer inv;
    if (!mpz_invert(inv.get_mpz_t(),norm.get_mpz_t(),n.get_mpz_t()))
        throw std::logic_error("unit norm had no inverse");
    Integer t=reduce(2*(a*a-3*b*b)*inv,n);
    const Integer disc=-3;
    Integer exponent=n-mpz_jacobi(disc.get_mpz_t(),n.get_mpz_t());
    const auto twos=mpz_scan1(exponent.get_mpz_t(),0);
    t=trace_power(t,exponent>>twos,n);
    for (mp_bitcnt_t j=0; ; ++j) {
        d=gcd(t-2,n);
        if (d==n) return {0,"joint-identity"};
        if (d>1) return {d,"dyadic"};
        if (j==twos) break;
        t=reduce(t*t-2,n);
    }
    if (budget==0) return {0,"no-residual-stage"};
    Integer m;
    mpz_sqrt(m.get_mpz_t(),budget.get_mpz_t());
    if (m*m<budget) ++m;
    if (!mpz_fits_ulong_p(m.get_mpz_t()) || m>std::numeric_limits<std::size_t>::max()/4)
        throw std::length_error("trace width exceeds this machine's index range");
    const auto width=static_cast<std::size_t>(m.get_ui());
    std::vector<Integer> babies(width), giants(width);
    Integer prev=2, curr=t;
    for (auto& minus_trace:babies) {
        minus_trace=reduce(-prev,n);
        Integer next=reduce(t*curr-prev,n);
        prev.swap(curr);
        curr.swap(next);
    }
    const Integer giant_step=prev;
    prev=2;
    curr=giant_step;
    for (auto& trace:giants) {
        trace=curr;
        Integer next=reduce(giant_step*curr-prev,n);
        prev.swap(curr);
        curr.swap(next);
    }
    const auto products=sumset_products(babies,giants,n);
    for (std::size_t j=0; j<width; ++j) {
        d=gcd(products[j],n);
        if (d==1) continue;
        if (d<n) return {d,"trace-block"};
        for (std::size_t i=0; i<width; ++i) {
            d=gcd(giants[j]+babies[i],n);
            if (d==1) continue;
            if (d<n) return {d,"trace-leaf"};
            const Integer center=m*Integer(j+1);
            const Integer exponents[2]={center-Integer(i),center+Integer(i)};
            for (const auto& candidate:exponents) {
                d=gcd(trace_power(t,candidate,n)-2,n);
                if (1<d && d<n) return {d,"trace-sign"};
                if (d==n) {
                    Integer factor=trace_resolve_multiple(n,t,candidate);
                    if (factor>1) return {factor,"trace-common-multiple"};
                }
            }
            // Reaching this point is impossible on distinct odd semiprimes
            // with the chosen public exponent and two live residual points.
            return {0,"unresolved-collision"};
        }
        throw std::logic_error("nonunit trace product contained only units");
    }
    return {0,"no-trace-collision"};
}

static void run_trace(const Integer& n, const Integer& budget, const Integer& a, const Integer& b) {
    const auto result=trace_probe(n,budget,a,b);
    if (result.divisor>0) {
        const auto pair=checked_pair(n,result.divisor,0,0,0);
        std::cout << "p=" << pair.large << " q=" << pair.small;
    } else std::cout << "no factor";
    std::cout << " method=" << result.method << '\n';
}

// Independently compute every block sequentially on small composite rings;
// then check factor pairs and the full-gcd branch through the solver.
static void self_test() {
    const auto trace_hit = trace_probe(2881,9,2,1);
    if (trace_hit.divisor!=43 && trace_hit.divisor!=67) throw std::logic_error("trace split failed");
    if (trace_probe(2881,9,1,0).divisor!=0) throw std::logic_error("identity trace split");
    const auto common = trace_probe(319,100,1,2);
    if (common.divisor!=11 && common.divisor!=29) throw std::logic_error("trace multiple resolution failed");
    std::size_t residue_checks = 0;
    const std::vector<Integer> moduli{323, 899, 3127, Integer("3099053008600862557429")};
    for (const auto& n : moduli) {
        for (const std::size_t width : {1,2,3,8,9,15,16,17,31,32,33,63,64,65,127,128,129}) {
            const auto [a,b] = block_offsets(width);
            const auto actual = sumset_products(a,b,n);
            Integer candidate = 0;
            for (const auto& value : actual) {
                Integer expected = 1;
                for (std::size_t k = 0; k < width; ++k) {
                    ++candidate;
                    expected = reduce(expected*candidate, n);
                }
                if (value != expected) throw std::logic_error("incorrect block value");
                ++residue_checks;
            }
        }
    }
    const std::vector<unsigned> primes{
        2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97
    };
    std::size_t pair_checks = 0;
    for (std::size_t i = 0; i < primes.size(); ++i) {
        for (std::size_t j = i; j < primes.size(); ++j) {
            const auto r = factor_blocks(Integer(primes[i])*primes[j]);
            const auto ar = adaptive_factor(Integer(primes[i])*primes[j]);
            if (ar.factors.small != primes[i] || ar.factors.large != primes[j])
                throw std::logic_error("incorrect adaptive factor pair");
            if (r.small != primes[i] || r.large != primes[j])
                throw std::logic_error("incorrect factor pair");
            ++pair_checks;
        }
    }
    const auto collision = factor_blocks(323);
    if (collision.leaf_gcds != 2) throw std::logic_error("full-gcd check failed");
    const auto full_column = sieve_offsets(77,{0,5,9},{2});
    const auto signed_hit = sieve_offsets(77,{-9,-5},{14,16});
    const auto miss = sieve_offsets(77,{-100,-91},{103,104});
    if (full_column.small!=7 || full_column.large!=11 || full_column.leaf_gcds!=2 ||
        signed_hit.small!=7 || signed_hit.block_gcds!=2 || miss.small!=0 || miss.block_gcds!=2)
        throw std::logic_error("sumset cases failed");
    const auto one_period = sieve_window(221,5,12,14,{-2,3,8});
    const auto last_period = sieve_window(221,5,1,13,{3});
    const auto interior = sieve_window(77,4,1,22,{3});
    const auto excluded = sieve_window(221,5,10,16,{0,4});
    if (one_period.small!=13 || one_period.leaf_gcds!=1 || last_period.small!=13 ||
        interior.small!=7 || interior.block_gcds==0 || excluded.small!=0)
        throw std::logic_error("residue window cases failed");
    auto invalid = [](const std::vector<Integer>& a, const std::vector<Integer>& b) {
        try { sieve_offsets(77,a,b); }
        catch (const std::invalid_argument&) { return true; }
        return false;
    };
    if (!invalid({}, {1}) || !invalid({2}, {}) || !invalid({-3}, {3}) || !invalid({75}, {2}))
        throw std::logic_error("invalid sumset was accepted");
    std::cout << "Signed offsets, clean miss, range guards, and sumset full-gcd scan passed.\n";
    std::cout << residue_checks << " exact block residues and " << pair_checks
              << " semiprime splits verified; gcd=N fallback passed.\n";
}

// Decimal integers separated by commas or whitespace. A comma requires a value on each side.
static std::vector<Integer> read_offsets(const char* path) {
    std::ifstream input(path);
    if (!input) throw std::invalid_argument(std::string("cannot open offset file: ")+path);
    std::vector<Integer> values;
    bool after_comma = false;
    for (;;) {
        input >> std::ws;
        if (input.peek()==std::char_traits<char>::eof()) {
            if (input.bad()) throw std::runtime_error("error reading offset file");
            if (after_comma || values.empty()) throw std::invalid_argument("missing offset value");
            return values;
        }
        if (input.peek()==',') {
            if (values.empty() || after_comma) throw std::invalid_argument("missing offset before comma");
            input.get();
            after_comma = true;
            continue;
        }
        std::string number;
        if (input.peek()=='-' || input.peek()=='+') {
            if (input.get()=='-') number.push_back('-');
        }
        if (!std::isdigit(input.peek())) throw std::invalid_argument("invalid decimal offset");
        while (std::isdigit(input.peek())) number.push_back(static_cast<char>(input.get()));
        const int next = input.peek();
        if (next!=std::char_traits<char>::eof() && next!=',' && !std::isspace(next))
            throw std::invalid_argument("expected a comma or whitespace between offsets");
        values.emplace_back(number,10);
        after_comma = false;
    }
}

int main(int argc, char** argv) {
    const bool blocks_only = argc==3 && std::string(argv[1])=="--blocks";
    const bool trace_mode = argc==6 && std::string(argv[1])=="--trace";
    const bool window_mode = argc==7 && std::string(argv[1])=="--window";
    if (argc!=2 && !blocks_only && !trace_mode && !window_mode && !(argc==5 && std::string(argv[1])=="--sumset")) {
        std::cerr << "Usage: block_sieve N | --blocks N | --sumset N offsetsA.csv offsetsB.csv | --window N M low high residues.csv | --trace N L a b | --self-test\n";
        return 2;
    }
    try {
        if (window_mode) {
            const auto r=sieve_window(Integer(argv[2],10),Integer(argv[3],10),
                Integer(argv[4],10),Integer(argv[5],10),read_offsets(argv[6]));
            if (r.small==0) std::cout << "no factor in window";
            else std::cout << "p=" << r.large << " q=" << r.small;
            std::cout << " block_width=" << r.width << " column_gcds=" << r.block_gcds
                      << " leaf_gcds=" << r.leaf_gcds << '\n';
            return 0;
        }
        if (trace_mode) {
            run_trace(Integer(argv[2],10),Integer(argv[3],10),Integer(argv[4],10),Integer(argv[5],10));
            return 0;
        }
        if (argc==5) {
            const Integer n(argv[2],10);
            const auto a = read_offsets(argv[3]), b = read_offsets(argv[4]);
            const auto start = std::chrono::steady_clock::now();
            const auto r = sieve_offsets(n,a,b);
            const auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start);
            if (r.small==0) std::cout << "no factor in sumset";
            else std::cout << "p=" << r.large << " q=" << r.small;
            std::cout << " rows=" << a.size() << " columns=" << b.size()
                      << " column_gcds=" << r.block_gcds << " leaf_gcds=" << r.leaf_gcds
                      << " seconds=" << seconds.count() << '\n';
            return 0;
        }
        if (std::string(argv[1]) == "--self-test") {
            self_test();
            return 0;
        }
        const Integer n(argv[blocks_only ? 2 : 1],10);
        const auto start = std::chrono::steady_clock::now();
        const auto run = blocks_only ? SearchResult{factor_blocks(n),"blocks-only",1,0} : adaptive_factor(n);
        const auto& r = run.factors;
        const auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start);
        std::cout << "N=" << n << " p=" << r.large << " q=" << r.small
                  << " method=" << run.method << " rounds=" << run.rounds << " square_tests=" << run.square_tests
                  << " block_width=" << r.width << " block_gcds=" << r.block_gcds
                  << " leaf_gcds=" << r.leaf_gcds << " seconds=" << seconds.count() << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
