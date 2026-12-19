// Exercise the original pattern engine before quotienting by automorphisms.
#ifndef QUOTIENT
#define REDUNDANT
#endif
#include "shape.hpp"
int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    ofstream order(argv[1]),expect(argv[2]);
    if (!order || !expect) return 3;
    int k,r,v;
    while (cin >> k >> r >> v) {
        assert(7<=k && k<=9 && r>=4 && r<=k && v>=1 && v<=V);
        Disk x{};
        x.k=k; x.r=r; x.v=v;
        for (int i=0;i<v;i++){
            cin >> x.m[i];
            assert(3<=x.m[i] && x.m[i]<=6);
            for (int j=0;j<x.m[i];j++){
                cin >> x.f[i][j];
                assert(0<=x.f[i][j] && x.f[i][j]<k);
            }
        }
        assert(cin);
        x.prepare();
        order<<k<<" "<<r;
        for (int j=0;j<v;j++){
            int i=x.ord[j];
            order<<" ";
            for(int t=0;t<x.m[i];t++) order<<x.f[i][t];
        }
        order<<'\n';
        #ifdef QUOTIENT
        uint64_t n=0;
        auto visit=[&](const Disk&){++n;};
        x.enumerate(visit,argc==3);
        expect<<n<<'\n';
        #else
        vector<string> records;
        auto collect=[&](const Disk& d) {
            string row;
            int first=d.dir[d.ord[0]][0];
            for(int j=0;j<d.v;j++){
                int i=d.ord[j];
                for(int t=0;t<d.m[i];t++) row+=char('0'+d.ang[i][t]);
                for(int t=0;t<d.m[i];t++) row+=char('0'+(d.dir[i][t]+6-first)%6);
            }
            records.push_back(row);
        };
        x.enumerate(collect,true);
        expect<<records.size()<<'\n';
        for(const auto& s:records)expect<<s<<'\n';
        #endif
    }
    return !cin.eof() || !order || !expect;
}
