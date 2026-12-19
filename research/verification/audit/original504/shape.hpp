#pragma once
#ifdef NDEBUG
#error "Enable assertions to use this verifier."
#endif
// A face lists tile ids counterclockwise around a junction.
// Ray t is between tiles f[t] (right) and f[t+1] (left).
#include <bits/stdc++.h>
using namespace std;
constexpr int V=12, K=9, E=6;
struct Corner { int i,t; };
struct Pattern { int g[6],d[6]; };
struct Disk{
    int k,r,v,id;
    int m[V],f[V][E],at[K][K],adj[V][E],back[V][E];
    int ord[V],start[V],deg[K],filled[K],turn[K],corners[K],ang[V][E],dir[V][E],slot[V][E];
    vector<vector<pair<Corner,Corner>>> autos;
    vector<Pattern> choices[V];
    int next(int i,int t)const{return t+1==m[i]?0:t+1;}
    int prev(int i,int t)const{return t==0?m[i]-1:t-1;}
    int position(int i,int a)const{for(int t=0;t<m[i];t++)if(f[i][t]==a)return t;abort();}
    string line()const{
        ostringstream o;
        o<<id<<" "<<k<<" "<<r<<" "<<v;
        for(int i=0;i<v;i++){o<<" "<<m[i];for(int t=0;t<m[i];t++)o<<" "<<f[i][t];}
        for(int i=0;i<v;i++){o<<" ";for(int t=0;t<m[i];t++)o<<dir[i][t];}
        return o.str();
    }
    void prepare(){
        memset(at,-1,sizeof at);
        memset(deg,0,sizeof deg);
        memset(turn,0,sizeof turn);
        memset(corners,0,sizeof corners);
        memset(filled,0,sizeof filled);
        for(int i=0;i<v;i++)for(int t=0;t<m[i];t++){
            int a=f[i][t],b=f[i][next(i,t)];
            assert(at[a][b]<0);at[a][b]=i;deg[a]++;
        }
        for(int i=0;i<v;i++)for(int t=0;t<m[i];t++){
            int a=f[i][t],b=f[i][next(i,t)];
            int j=adj[i][t]=at[b][a];back[i][t]=j<0?-1:position(j,b);
            assert((j<0)==(a<r && b==(a+1)%r));
        }
        bool used[V]={};
        for(int step=0;step<v;step++){
            int best=-1000,q=-1,st=-1;
            for(int i=0;i<v;i++)if(!used[i]){
                int score=0,s=-1;
                for(int t=0;t<m[i];t++){
                    int a=f[i][t],j=adj[i][t];
                    if(j>=0 && used[j]){score+=100;s=t;}
                    if(a>=r)score+=10+filled[a]*5-deg[a];
                    if(j<0)score+=1;
                }
                if((!step||s>=0)&&score>best){best=score;q=i;st=s;}
            }
            assert(q>=0);
            ord[step]=q;start[q]=step?st:0;used[q]=true;
            for(int t=0;t<m[q];t++)filled[f[q][t]]++;
        }
        memset(filled,0,sizeof filled);
        auto forbidden=[](int z){return (z&(z>>3))||((z&21)==21)||((z&42)==42);};
        for(int i=0;i<v;i++){
            Pattern x{};
            auto gen=[&](auto&&self,int t,int sum)->void{
                if(t==m[i]){
                    if(sum!=6)return;
                    int sp=0,d=0;
                    for(int u=0;u<m[i];u++){
                        int s=(start[i]+u)%m[i];
                        if(u) d+=x.g[s];
                        x.d[s]=d;
                        if(adj[i][s]<0)sp|=1<<d;
                    }
                    if(!forbidden(sp))choices[i].push_back(x);
                    return;
                }
                for(int a=1;a<=3 && sum+a<=6;a++){
                    x.g[t]=a;self(self,t+1,sum+a);
                }
            };
            gen(gen,0,0);
        }
        int p[K];iota(p,p+k,0);
        for(int rev:{1,-1})for(int s=0;s<r;s++){
            for(int a=0;a<r;a++)p[a]=(s+rev*a+r)%r;
            do{
                bool ok=true;
                vector<pair<Corner,Corner>> pairs;
                for(int i=0;i<v && ok;i++){
                    int a=p[f[i][0]],b=p[f[i][1]],j=rev==1?at[a][b]:at[b][a];
                    if(j<0||m[i]!=m[j]){ok=false;break;}
                    int u=position(j,a);
                    for(int t=0;t<m[i];t++){
                        int h=(u+rev*t+m[i])%m[i];
                        if(p[f[i][t]]!=f[j][h]){ok=false;break;}
                        if(i!=j||t!=h)pairs.push_back({{i,t},{j,h}});
                    }
                }
                if(ok&&!pairs.empty())autos.push_back(pairs);
            }while(next_permutation(p+r,p+k));
        }
    }
    bool allowed(){
        #ifndef REDUNDANT
        for(auto& A:autos){
            for(auto [a,b]:A){
                int x=ang[a.i][a.t],y=ang[b.i][b.t];
                if(x>y)return false;
                if(x<y)break;
            }
        }
#endif
        // Follow straight continuations to detect chords and three-ray separators.
        for(int i=0;i<v;i++){
            fill(slot[i],slot[i]+6,-2);
            for(int t=0;t<m[i];t++)slot[i][dir[i][t]]=adj[i][t];
        }
        for(int i=0;i<v;i++){
            int z=0;
            for(int t=0;t<m[i];t++){
                int d=dir[i][t],j=adj[i][t];
                for(int l=0;j>=0&&l<v;l++)j=slot[j][d];
                if(j==-1)z|=1<<d;
            }
            if((z&(z>>3))||(z&21)==21||(z&42)==42)return false;
        }
        return true;
    }
    template<class F>void enumerate(F& action,bool tighter=false){
        bool used[V]={};
        auto rec=[&](auto&& self,int step)->void{
            if(step==v){
                if(allowed())action(*this);
                return;
            }
            int i=ord[step],s=start[i];
            #ifdef REDUNDANT
            constexpr int initial=2; // rotate the coordinate frame by 120 degrees
#else
            constexpr int initial=0;
#endif
            int rot=step?(dir[adj[i][s]][back[i][s]]+3)%6:initial;
            for(auto& x:choices[i]){
                bool ok=true;
                for(int t=0;t<m[i];t++){
                    int a=f[i][t],l=3-x.g[t],w=turn[a]+l;
                    int j=adj[i][t],d=(x.d[t]+rot)%6;
                    if(j>=0&&used[j]&&(dir[j][back[i][t]]+3)%6!=d){ok=false;break;}
                    if(a<r){
                        if(w>(tighter?4:6)){ok=false;break;}
                    }else{
                        int rem=deg[a]-filled[a]-1;
                        if(w>6||w+2*rem<6||corners[a]+(l>0)+rem<4){ok=false;break;}
                    }
                    dir[i][t]=d;
                }
                if(!ok)continue;
                for(int t=0;t<m[i];t++){
                    int a=f[i][t];ang[i][t]=x.g[t];turn[a]+=3-x.g[t];filled[a]++;corners[a]+=x.g[t]<3;
                }
                used[i]=true;self(self,step+1);used[i]=false;
                for(int t=0;t<m[i];t++){
                    int a=f[i][t];turn[a]-=3-x.g[t];filled[a]--;corners[a]-=x.g[t]<3;
                }
            }
        };
        rec(rec,0);
    }
};
inline vector<Disk> disks(istream &in){
    vector<Disk> ds;int k,r,v;
    while(in>>k>>r>>v){
        Disk d{};d.k=k;d.r=r;d.v=v;d.id=ds.size();
        assert((k==5||k==9)&&r>=4&&r<=k&&v>=1&&v<=V);
        for(int i=0;i<v;i++){
            in>>d.m[i];assert(in&&d.m[i]>=3&&d.m[i]<=E);
            for(int t=0;t<d.m[i];t++){
                in>>d.f[i][t];assert(in&&d.f[i][t]>=0&&d.f[i][t]<k);
            }
        }
        d.prepare();ds.push_back(move(d));
    }
    return ds;
}
