#include <cmath>
#include <iostream>
#include <numeric>
using I = long long;

// Designed for the exhaustive small-input study. All intermediates fit in int64.
int main() {
    I n, t;
    while (std::cin >> n >> t) {
        if(n < 3 || n > 1000000 || t < 1 || t > 5000) return 2;
        const I d = n*t;
        I floor = std::sqrt(static_cast<long double>(d));
        while((floor+1)*(floor+1) <= d) ++floor;
        while(floor*floor > d) --floor;
        I p=0, q=1, a=floor, previous=0, current=1;
        for(I step=1; ; ++step) {
            const I next = (a*current + previous) % n;
            previous=current; current=next;
            p=a*q-p;
            q=(d-p*p)/q;
            a=(floor+p)/q;
            const I sign = step%2 ? -1 : 1;
            if ((current*current - sign*q) % n != 0) return 3;
            if(q>1 && 2*p%q==0) {
                std::cout << n << ' ' << t << ' ' << p << ' ' << q << ' '
                          << sign << ' ' << current << ' ' << step << '\n';
                break;
            }
            if(q==1) return 4;
        }
    }
}
