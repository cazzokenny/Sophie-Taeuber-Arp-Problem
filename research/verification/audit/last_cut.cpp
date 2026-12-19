// Study 15 section 8. Recompute the six residue images by varying the
// fraction of a cut in both models. Products fit signed 64-bit arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::vector;
using I = std::int64_t;
constexpr I P = 119989756886297LL;
constexpr int top = 1692338;
constexpr std::array<int,8> weights{
    254744,289779,716677,833152,1198076,1575863,1657303,1692338};
bool prime(int n) {
    if (n < 2) return false;
    for (int r=2; r*r<=n; ++r) if (n%r==0) return false;
    return true;
}
struct Path {
    int k, m, f;
    vector<unsigned char> mask;
    Path(int weight,int first,int index)
        : k(weight), m(first), f(index), mask(first-1,63) {}
    I remove(int q, I invP, const vector<int>& ratio, const vector<unsigned char>& bits) {
        I d=(24LL*k*k%q)*invP%q;
        I left=0;
        for (int t=m;t>=2;--t) {
            auto &x=mask[m-t];
            x &= bits[d];
            left += (x!=0);
            if (t!=2 && ((m-t)&1)==f) d=d*ratio[t]%q;
        }
        return left;
    }
};
int main(int argc,char**argv) {
#ifdef NDEBUG
    return 2;
#endif
    assert(argc==2);
    int q=std::atoi(argv[1]);
    assert(q>=top && q<=2700000);
    vector<Path> paths;
    I total=0;
    for (int k:weights) for (int m:{k-1,k-2}) for (int start:{0,1}) {
        paths.emplace_back(k,m,start);
        total+=m-1;
    }
    std::cout<<"start "<<q<<" paths "<<paths.size()<<" positions "<<total
             <<" conditions "<<6*total<<std::endl;
    for (int it=1;it<=96;++it) {
        do {++q;} while (!prime(q));
        assert(q>top && q<3000000 && P%q!=0);
        vector<int> inv(q), ratio(top+1);
        vector<unsigned char> bits(q,0);
        inv[1]=1;
        for (int v=2;v<q;v++) {
            inv[v]=q-(I(q/v)*inv[q%v])%q;
            assert(I(v)*inv[v]%q==1);
            if (v<=top) {
                I r=I(v-1)*inv[v]%q;
                ratio[v]=int(r*r%q);
            }
        }
        // For z=0 or 1 the right side is nonzero in all six cases.
        // Base: d*z*(1-z)=i-(i+j)*z.  Y: d*z^2*(1-z)=j-(1+j)*z.
        for (I z=2;z<q;z++) {
            const I r=I(inv[z])*inv[q+1-z]%q;
            const I w=r*inv[z]%q;
            for (I j=1;j<=2;j++) {
                I y=(4*q+j-(1+j)*z)*w%q;
                bits[y]|=1<<(j-1);
                for (I i=1;i<=2;i++) {
                    I b=(4*q+i-(i+j)*z)*r%q;
                    bits[b]|=1<<(2*i+j-1);
                }
            }
        }
        I left=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:left)
        for (int u=0;u<int(paths.size());u++)
            left+=paths[u].remove(q,inv[P%q],ratio,bits);
        if (it==1 || it%10==0 || !left)
            std::cout<<it<<" primes through "<<q<<" survivors "<<left<<std::endl;
        if (!left) {
            for (const auto& path:paths) {
                assert(std::all_of(path.mask.begin(),path.mask.end(),[](auto b){return b==0;}));
            }
            std::cout<<"All six cases excluded at every position."<<std::endl;
            return 0;
        }
    }
    return 1;
}
