// Fixed-point coefficients of a finite Euler product on a logarithmic grid.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <vector>

using I64=std::int64_t;
using U64=std::uint64_t;
using Wide=__int128;
constexpr I64 F=I64(1)<<48;

struct HarmonicStats {
    I64 smooth_sum, coefficient_l1, log_norm_bound;
    U64 prime_count, term_count;
};

extern "C" int smooth_harmonics(const char* decimal_d, unsigned xlog, unsigned blog, unsigned bins,
                                const U64* thresholds, const I64* weights, I64* peaks, HarmonicStats* stats) {
    if (!decimal_d || !thresholds || !weights || !peaks || !stats || blog<9 || blog>30 || xlog<=blog ||
        xlog>2*blog || xlog>59 || xlog-blog>29 || bins<32 || bins>1024 || (bins&(bins-1))) return 1;
    try {
        mpz_class d(decimal_d,10);
        if (d<=1 || !mpz_divisible_2exp_p(d.get_mpz_t(),2)) return 1;
        const U64 B=U64(1)<<blog;
        const unsigned K=xlog*bins;
        std::vector<I64> deriv(K+1), coeff(K+1);
        std::vector<bool> composite(B/2);
        *stats={};
        unsigned index=0;
        for (U64 p=3; p<B; p+=2) {
            if (composite[p/2]) continue;
            if (p*p<B)
                for (U64 j=p*p; j<B; j+=2*p) composite[j/2]=true;
            ++stats->prime_count;
            const int sign=mpz_kronecker_ui(d.get_mpz_t(),p);
            if (!sign) continue;
            stats->log_norm_bound+=(F+p-2)/(p-1);
            while (index+1<=blog*bins && thresholds[index+1]<=p) ++index;
            if (index==0) return 2;
            U64 power=p;
            int parity=sign;
            for (unsigned j=index; j<=K; j+=index) {
                const I64 term=static_cast<I64>((Wide(index)*F)/power);
                const Wide total=Wide(deriv[j])+parity*term;
                if (total>std::numeric_limits<I64>::max() || total<=std::numeric_limits<I64>::min()) return 2;
                deriv[j]=static_cast<I64>(total);
                ++stats->term_count;
                if (j+index>K) break;
                if (power>std::numeric_limits<U64>::max()/p) return 2;
                power*=p;
                parity*=sign;
            }
        }
        coeff[0]=F;
        stats->coefficient_l1=F;
        Wide weighted=Wide(F)*weights[0];
        const unsigned first=static_cast<unsigned>(std::find_if(deriv.begin(),deriv.end(),
                                               [](I64 c){return c!=0;})-deriv.begin());
        for (unsigned j=first; j<=K; ++j) {
            // The dot product is <= max_deriv * sum |coeff_i| < 2^126.
            Wide sum=0;
            for (unsigned i=first; i<=j; ++i) sum+=Wide(deriv[i])*coeff[j-i];
            const Wide value=sum/(Wide(j)*F);
            if (value>std::numeric_limits<I64>::max() || value<=std::numeric_limits<I64>::min()) return 2;
            const I64 a=static_cast<I64>(value);
            if (std::numeric_limits<I64>::max()-stats->coefficient_l1<std::abs(a)) return 2;
            coeff[j]=a;
            stats->coefficient_l1+=std::abs(a);
            weighted+=Wide(a)*weights[j];
        }
        stats->smooth_sum=static_cast<I64>(weighted/F);
        // Evaluate the quadratic weight at a fixed mesh in t=X/p. Terms with
        // m=t enter with weight zero, so the weighted sum is continuously differentiable.
        constexpr U64 mesh=256;
        const unsigned levels=xlog-blog;
        I64 harmonic=0, s0=0, s1=0;
        U64 m=0;
        for (unsigned j=0; j<levels; ++j) {
            I64 peak=0;
            for (U64 u=0; u<=mesh; ++u) {
                U64 numerator=(U64(1)<<j)*(mesh+u);
                U64 stop=numerator/mesh;
                while (m<stop) {
                    ++m;
                    if (m&1) {
                        int sign=mpz_kronecker_ui(d.get_mpz_t(),m);
                        harmonic+=sign*(F/static_cast<I64>(m));
                        s0+=sign;
                        s1+=sign*static_cast<I64>(m);
                    }
                }
                Wide t1=Wide(2)*F*s0*mesh/numerator;
                Wide t2=Wide(F)*s1*mesh*mesh/(Wide(numerator)*numerator);
                I64 value=static_cast<I64>(Wide(harmonic)-t1+t2);
                peak=std::max(peak,I64(std::abs(value)));
            }
            peaks[j]=peak;
        }
        return 0;
    } catch (...) {return 3;}
}
