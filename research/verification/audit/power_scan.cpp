// Complementary traversal of the prime-power reduction in Study 15.
// Build with g++ -O3 -std=c++17 power_scan.cpp. Assertions must stay enabled.
#ifdef NDEBUG
#error Assertions must stay enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Z = std::int64_t;
using Wide = __int128_t;
constexpr Z K=1692338, P=119989756886297, X=6000000000000LL, D=1477120;
std::vector<Z> divisors(Z n) {
    std::vector<Z> out;
    for (Z t=1; t<=n; ++t) if (n%t==0) out.push_back(t);
    return out;
}
int main() {
    Z seen=0, hits=0, rows=0;
    for (Z k : {254744,289779,716677,833152,1198076,1575863,1657303,1692338}) {
        Z visits=0, orders=0;
        for (Z d : divisors(k)) {
            if (d<4211) continue;
            for (Z w : divisors(d)) {
                const Z y=d/w;
                if (w>2015 || std::gcd(y,w)!=1) continue;
                // c >= w², c < U/D, U = d*x <= 2*d².
                if (D*w*w>=2*d*d) continue;
                const Z y2=y*y, w2=w*w;
                const Z low=std::max({(35450885+d-1)/d,(y2+2*d-1)/(2*d),D*w2/d+1});
                for (Z x=low; x<=2*d; ++x) {
                    ++visits;
                    if (std::gcd(x,d)!=1) continue;
                    const Z U=x*d;
                    if (U>X) continue;
                    const Z x2=x*x, big=std::max(x2,y2), small=std::min(x2,y2);
                    const Z gap=(U-1)/D;
                    for (Z m=1; m*big<=2*U; ++m) {
                        const Z a=m*big;
                        const Z start=std::max(Z(1),(a-gap+small-1)/small);
                        const Z end=std::min(a+gap,2*U)/small;
                        for (Z n=start; n<=end; ++n) {
                            const Z b=n*small, c=std::abs(a-b);
                            if (!c || c%w2 || Wide(P)*c>=Wide(48)*K*U) continue;
                            if (std::gcd(U,std::gcd(a,b))!=1) continue;
                            const Z C=c/w2;
                            assert(m*n<=4*w2);
                            Wide den=Wide(P)*m*n*C;
                            if (den%96 || den>=Wide(192)*K*U) continue;
                            const Z J=Z(den/96);
                            std::cout << "Record " << k << " " << d << " " << w << " "
                                      << x << " " << y << " " << U << " " << std::max(a,b)
                                      << " " << std::min(a,b) << " " << c << " " << J << '\n';
                            ++rows;
                            for (int flip=0; flip<=1; ++flip) {
                                ++orders;
                                const Z l=flip ? a : b, r=flip ? b : a;
                                // Scan every parent weight. Use the original equality in wide integers.
                                for (Z g=2;g<K;++g) {
                                    if (Wide(2)*g*U>Wide(K)*l) break;
                                    Wide delta=Wide(g)*r-J;
                                    if (delta<=0 || delta%l) continue;
                                    Wide h=delta/l;
                                    if (h>=1 && h<g) ++hits;
                                }
                            }
                        }
                    }
                }
            }
        }
        std::cout << k << " factor visits " << visits << " orders " << orders << '\n';
        seen+=visits;
    }
    std::cout << "Total factor visits " << seen << " records " << rows << " hits " << hits << '\n';
    assert(rows==1 && hits==0);
}
