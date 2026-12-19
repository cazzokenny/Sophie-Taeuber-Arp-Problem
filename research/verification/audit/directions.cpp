// A second exact enumeration at the angular stage. The old traversal
// supplies comparison data only. All angles in one disk fit in 40 trits.
#include "model.hpp"
#include "matrix504.hpp"
using Code=uint64_t;
struct Fan { int offset[6],turn[6]; };
struct Alternative {
    int k,r,v,n[12]{},tile[12][6]{},owner[9][9]{},ix[9][9]{};
    int rev[12][6]{},slot[12][6]{},step[12][6]{},dir[12][6]{};
    int order[12]{},start[12]{},remaining[9]{},sum[9]{},positive[9]{};
    int key[48]{},pos[12][6]{},length=0;
    vector<array<int,48>> sym;
    vector<Fan> fan[12];
    vector<Code> result;
    static bool contains(int a,int b){return (a&b)==b;}
    static bool split(int m){
        for(int a=0;a<3;a++)if(contains(m,9<<a))return true;
        return contains(m,21)||contains(m,42);
    }
    explicit Alternative(const Disk& d):k(d.k),r(d.r),v(d.v){
        memset(owner,-1,sizeof owner);
        for(int i=0;i<v;i++){
            n[i]=d.m[i];
            for(int j=0;j<n[i];j++){
                int a=tile[i][j]=d.f[i][j], b=d.f[i][(j+1)%n[i]];
                pos[i][j]=length++;
                owner[a][b]=i;ix[a][b]=j;remaining[a]++;
            }
        }
        assert(length<=40);
        for(int i=0;i<v;i++)for(int j=0;j<n[i];j++){
            int a=tile[i][j],b=tile[i][(j+1)%n[i]];
            rev[i][j]=owner[b][a];
            slot[i][j]=ix[b][a];
        }
        for(int sign:{-1,1})for(int s=0;s<r;s++)makeSym(s,sign);
        int visited=0;
        // Prefer faces with more determined neighbours and fewer free rays.
        for(int depth=0;depth<v;depth++){
            int best=-10000,at=-1;
            for(int i=0;i<v;i++)if(!(visited>>i&1)){
                int anchor=0,seen=0,score=n[i]*3;
                for(int j=0;j<n[i];j++){
                    int b=rev[i][j];
                    if(b>=0 && (visited>>b&1)){seen++;anchor=j;}
                    if(tile[i][j]>=r)score+=4;
                }
                score+=100*seen;
                if(score>best && (!depth||seen)){
                    best=score;at=i;start[i]=anchor;
                }
            }
            assert(at>=0);
            order[depth]=at;visited|=1<<at;
            // Each fan is a subset of the six rays, one of which is fixed.
            for(unsigned m=1;m<64;m+=2)if(__builtin_popcount(m)==n[at]){
                Fan f{};
                int j=start[at],spokes=0;
                for(int a=0;a<6;a++)if(m>>a&1){
                    f.offset[j]=a;
                    if(rev[at][j]<0)spokes|=1<<a;
                    j=(j+1)%n[at];
                }
                bool good=!split(spokes);
                for(int a=0;a<n[at];a++){
                    int prev=(a+n[at]-1)%n[at];
                    int gap=(f.offset[a]-f.offset[prev]+6)%6;
                    if(gap>3)good=false;
                    f.turn[a]=3-gap;
                }
                if(good)fan[at].push_back(f);
            }
        }
        visit(0,0);
        sort(result.begin(),result.end());
        assert(adjacent_find(result.begin(),result.end())==result.end());
    }
    // Mapping the outer cycle determines the entire map. Extend across
    // a directed edge with two known endpoints until all faces are read.
    void makeSym(int s,int sign){
        int image[9],seen=0;fill(image,image+9,-1);
        for(int i=0;i<r;i++)image[i]=(s+r+sign*i)%r;
        array<int,48> map{};
        for(int depth=0;depth<v;depth++){
            bool found=false;
            for(int i=0;i<v && !found;i++)if(!(seen>>i&1)){
                for(int j=0;j<n[i];j++){
                    int a=image[tile[i][j]],b=image[tile[i][(j+1)%n[i]]];
                    if(min(a,b)<0)continue;
                    if(sign<0)swap(a,b);
                    int other=owner[a][b];if(other<0 || n[other]!=n[i])return;
                    int t=ix[a][b]+(sign<0);
                    for(int l=0;l<n[i];l++){
                        int u=(j+l)%n[i],p=(t+n[i]+l*sign)%n[i];
                        int& target=image[tile[i][u]];
                        if(target>=0 && target!=tile[other][p])return;
                        target=tile[other][p];map[pos[i][u]]=pos[other][p];
                    }
                    seen|=1<<i;found=true;break;
                }
            }
            assert(found);
        }
        if(set<int>(image,image+k).size()!=size_t(k))return;
        for(int i=0;i<length;i++)if(map[i]!=i){sym.push_back(map);return;}
    }
    void finish(){
        for(auto& map:sym)for(int i=0;i<length;i++){
            int x=key[i],y=key[map[i]];
            if(x<y)break;
            if(y<x)return;
        }
        // Propagate each exiting ray *backwards* to all junctions which
        // see the same boundary via a straight segment.
        int reach[12]{};
        for(int i=0;i<v;i++)for(int j=0;j<n[i];j++)if(rev[i][j]<0){
            int ray=dir[i][j],p=i;
            for(int count=0;count<v;count++){
                reach[p]|=1<<ray;
                int q=step[p][(ray+3)%6];
                if(q<0)break;
                p=q;
            }
        }
        for(int i=0;i<v;i++)if(split(reach[i]))return;
        Code c=0;
        for(int i=0;i<length;i++)c=c*3+key[i];
        result.push_back(c);
    }
    void visit(int depth,int visited){
        if(depth==v){finish();return;}
        int i=order[depth],a=start[i];
        int phi=depth?(dir[rev[i][a]][slot[i][a]]+3)%6:0;
        for(auto& f:fan[i]){
            int j=0;
            for(;j<n[i];j++){
                int t=tile[i][j],z=rev[i][j];
                int b=(phi+f.offset[j])%6;
                if(z>=0 && (visited>>z&1) && (b+3)%6!=dir[z][slot[i][j]])break;
                int angle=sum[t]+f.turn[j];
                if(angle>(t<r?4:6))break;
                if(t>=r && angle+2*(remaining[t]-1)<6)break;
                if(t>=r && remaining[t]==1 && positive[t]+(f.turn[j]!=0)<4)break;
                dir[i][j]=b;
            }
            if(j<n[i])continue;
            fill(step[i],step[i]+6,-1);
            for(j=0;j<n[i];j++){
                int t=tile[i][j];
                remaining[t]--;sum[t]+=f.turn[j];positive[t]+=f.turn[j]!=0;
                step[i][dir[i][j]]=rev[i][j];key[pos[i][j]]=2-f.turn[j];
            }
            visit(depth+1,visited|(1<<i));
            for(j=0;j<n[i];j++){
                int t=tile[i][j];
                remaining[t]++;sum[t]-=f.turn[j];positive[t]-=f.turn[j]!=0;
            }
        }
    }
};
int main(){
    auto src=disks(cin);
    long long terms[10]{};
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(src.size());i++){
        auto& d=src[i];
        Alternative alt(d);
        vector<Code> classic;
        auto emit=[&](Disk& z){
            Geometry g;assert(g.init(z));confirm(z,g);
            Code c=0;
            for(int l=0;l<z.v;l++)for(int j=0;j<z.m[l];j++)c=3*c+(z.ang[l][j]-1);
            classic.push_back(c);
        };
        d.enumerate(emit,true);sort(classic.begin(),classic.end());
        if(classic!=alt.result){
            cerr<<"Disagreement at "<<i<<" ordinary "<<classic.size()<<" second "<<alt.result.size()<<endl;
            abort();
        }
        #pragma omp atomic
        terms[d.r]+=classic.size();
    }
    long long total=0;
    for(int r=4;r<=9;r++)if(terms[r]){cout<<"r "<<r<<" identical angular words "<<terms[r]<<endl;total+=terms[r];}
    cout<<"Free bases and constraints verified. Angular lists agree on "<<src.size()<<" disks, total "<<total<<endl;
    assert((src.size()==4&&total==14)||(src.size()==1405&&total==8771834));
}
