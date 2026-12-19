#include "solve.hpp"
// Each unresolved cell system aborts the run. Only positive certificates count.
// Code 4 is deliberately passed to a second, arbitrary-integer Python stage.
string emit(const Solver &s) {
    assert(s.guess<=LIMIT && s.guess>0 && s.guess%3==0);
    I coord[D]={};
    for(int j=0;j<s.n;j++){
        auto [p,q]=s.value[j];
        assert(q>=1 && s.guess%q==0 && abs(p)<q);
        coord[j]=I(s.guess/q)*p;
    }
    ostringstream out;
    out<<s.guess;
    for(int a=0;a<s.k;a++)for(auto &h:s.B[a]){
        I b=h[D]*s.guess;
        for(int j=0;j<s.n;j++)b+=h[j]*coord[j];
        out<<" "<<b;
    }
    return out.str();
}
int main(int argc,char**argv){
    init_grid();
    if(argc!=2)return 1;
    auto ds=disks(cin);
    int k=atoi(argv[1]);
    assert((k==9&&ds.size()==1405)||(k==5&&ds.size()==4));
    I total[10][6]={};
    vector<string> out;
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(ds.size());i++){
        Disk& src=ds[i]; assert(src.k==k);
        Solver s;
        I num[6]={};
        auto visit=[&](Disk& d){
            num[0]++;
            // In a five-cell coarsening, any of the r outer cells can be heavy.
            for(int h=0;h<(k==5?d.r:1);h++){
                if(!s.init(d,k==5?h:-1))abort();
                int code=s.run();
                for(int pass=1;code<0 && pass<8;pass++)code=s.run(pass);
                if(code<1 || code>4 || (k==5 && code==4)){
                    cerr<<"UNRESOLVED "<<code<<" "<<h<<" "<<d.line()<<endl;
                    abort();
                }
                num[code]++;num[5]++;
                if(code==4){
                    string line=emit(s);
                    #pragma omp critical
                    out.push_back(line);
                }
            }
        };
        src.enumerate(visit,true);
        #pragma omp critical
        for(int j=0;j<6;j++)total[src.r][j]+=num[j];
    }
    sort(out.begin(),out.end());
    for(auto &s:out)cout<<s<<"\n";
    I all[6]={};
    cerr<<"k="<<k<<" disks="<<ds.size()<<" grid="<<grid.size()<<endl;
    cerr<<"r     maps    linear  fraction   lcm   unique   systems\n";
    for(int r=4;r<=k;r++){
        cerr<<r;for(int j=0;j<6;j++){all[j]+=total[r][j];cerr<<" "<<total[r][j];}cerr<<endl;
    }
    cerr<<"all";for(I z:all)cerr<<" "<<z;cerr<<endl;
    assert(all[1]+all[2]+all[3]+all[4]==all[5]);
#ifndef REDUNDANT
    assert(all[5]==(k==9?8771834:62));
#endif
}
