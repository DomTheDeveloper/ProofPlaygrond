// Direct quadratic-ring reference for the trace probe (two deterministic sweeps).
// Build next to the published block_sieve.cpp:
// c++ -O2 -std=c++17 verify_trace.cpp -lgmpxx -lgmp -o verify_trace && ./verify_trace
#define main block_sieve_program_main
#include "block_sieve.cpp"
#undef main

struct QuadraticPoint { Integer x, y; };

static QuadraticPoint ring_multiply(const QuadraticPoint& z, const QuadraticPoint& w,
                                    const Integer& n) {
    return {reduce(z.x*w.x-3*z.y*w.y,n), reduce(z.x*w.y+z.y*w.x,n)};
}

static QuadraticPoint ring_power(QuadraticPoint z, Integer e, const Integer& n) {
    QuadraticPoint result{1,0};
    while (e>0) {
        if (mpz_odd_p(e.get_mpz_t())) result=ring_multiply(result,z,n);
        e>>=1;
        if (e>0) z=ring_multiply(z,z,n);
    }
    return result;
}

static bool trial_prime(unsigned x) {
    if (x<2) return false;
    for (unsigned d=2; d<=x/d; ++d) if (x%d==0) return false;
    return true;
}

static std::vector<unsigned> reference_steps(unsigned budget) {
    std::vector<unsigned> steps;
    for (unsigned p=2; p<=budget; ++p) if (trial_prime(p)) {
        unsigned b=p;
        while (b<=budget/p) b*=p;
        steps.push_back(b);
    }
    return steps;
}

static bool reference_hit(const Integer& n, const Integer& a, const Integer& b,
                          const std::vector<unsigned>& steps) {
    const Integer neighbor=n+1;
    if (mpz_perfect_square_p(neighbor.get_mpz_t())) return true;
    const Integer norm=reduce(a*a+3*b*b,n);
    Integer d=gcd(norm,n);
    if (d>1) return d<n;
    Integer inv;
    if (!mpz_invert(inv.get_mpz_t(),norm.get_mpz_t(),n.get_mpz_t()))
        throw std::logic_error("reference inverse failed");
    QuadraticPoint z{reduce((a*a-3*b*b)*inv,n),reduce(2*a*b*inv,n)};
    const Integer E=n-mpz_si_kronecker(-3,n.get_mpz_t());
    const auto twos=mpz_scan1(E.get_mpz_t(),0);
    z=ring_power(z,E>>twos,n);
    auto identity_gcd = [&]() -> Integer {
        const Integer dx=z.x-1;
        const Integer coordinate_gcd=gcd(dx,z.y);
        return gcd(coordinate_gcd,n);
    };
    for (mp_bitcnt_t i=0; ; ++i) {
        d=identity_gcd();
        if (d>1) return d<n;
        if (i==twos) break;
        z=ring_multiply(z,z,n);
    }
    for (const auto e:steps) {
        z=ring_power(z,Integer(e),n);
        d=identity_gcd();
        if (d>1) return d<n;
    }
    return false;
}

static std::size_t trace_sweep(unsigned prime_limit, unsigned base_min, unsigned base_max,
                               unsigned fixed_budget, std::size_t& common_resolutions) {
    std::size_t checked=0;
    for (unsigned q=5; q<=prime_limit; ++q) if (trial_prime(q))
        for (unsigned p=q+1; p<=prime_limit; ++p) if (trial_prime(p)) {
            const Integer n=p*q;
            Integer s;
            mpz_sqrt(s.get_mpz_t(),n.get_mpz_t());
            const unsigned budget=fixed_budget ? fixed_budget : (s.get_ui()+1)/6;
            const auto steps=reference_steps(budget);
            for (unsigned a=base_min; a<=base_max; ++a)
                for (unsigned b=base_min; b<=base_max; ++b) {
                    const auto probe=trace_probe(n,Integer(budget),Integer(a),Integer(b));
                    const bool success=probe.divisor>0;
                    if (success!=reference_hit(n,Integer(a),Integer(b),steps) ||
                        (success && probe.divisor!=q && probe.divisor!=p))
                        throw std::logic_error("trace factor disagrees with direct ring checkpoints");
                    if (std::string(probe.method)=="trace-common-multiple") ++common_resolutions;
                    ++checked;
                }
        }
    return checked;
}

int main() {
    std::size_t common=0;
    const auto small=trace_sweep(127,0,11,0,common);
    const auto large=trace_sweep(79,1,5,4096,common);
    if (small!=58464 || large!=4750 || common!=194)
        throw std::logic_error("trace coverage totals changed");
    std::cout << small << " public-budget and " << large
              << " 64-by-64-grid comparisons passed; "
              << common << " common multiples resolved.\n";
}
