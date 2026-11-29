// Counts majority hits per observed gap or tip in a triangle of known prime pairs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

std::vector<int> primes_up_to_count(int k) {
    std::vector<int> p;
    for (int n=2; static_cast<int>(p.size())<k; ++n) {
        bool prime=true;
        for (int d:p) {
            if (static_cast<long long>(d)*d>n) break;
            if (n%d==0) {prime=false;break;}
        }
        if (prime) p.push_back(n);
    }
    return p;
}
void census(int m) {
    auto p=primes_up_to_count(m+1);
    std::vector<std::int64_t> tip(m);
    for (int j=0;j<m;++j) tip[j]=std::int64_t(p[j])*p[j+1];
    std::vector<int> maxima(2*m),in_row(2*m),touched;
    for (int j=0;j<m;++j) {
        int upper=0;
        for (int i=0;i<=j;++i) {
            auto n=std::int64_t(p[j+1])*p[i];
            while (tip[upper]<n) ++upper;
            int cell=2*upper+(tip[upper]==n);
            if (in_row[cell]++==0) touched.push_back(cell);
        }
        for (int cell:touched) {
            maxima[cell]=std::max(maxima[cell],in_row[cell]);
            in_row[cell]=0;
        }
        touched.clear();
    }
    int occupied=0,hits=0;
    for (int n:maxima) {occupied+=n>0;hits+=n;}
    std::cout << m << ',' << std::int64_t(m)*(m+1)/2 << ',' << occupied << ',' << hits << '\n';
}
int main() {
    std::cout << "teeth,pairs,occupied_transcripts,best_exact_row\n";
    for (int m:{15,63,255,511,1023,2047,4095,8191}) census(m);
}
