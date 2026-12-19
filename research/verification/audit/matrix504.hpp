// Reconstruct the necessary constraints from incidence data. Check that
// the proposed free coordinates span every rational solution by finding
// a full complementary rank over a finite field.
static bool rankMod(const Disk& d, int n,int p){
    int pivot[24][24]{},rank=0;
    for(int i=0;i<d.v;++i)for(int t=0;t<d.m[i];++t){
        int j=d.adj[i][t],c=d.dir[i][t]%3;
        if(j<i)continue;
        int a[24]{};
        if(c!=0){a[2*i]=1;a[2*j]=p-1;}
        if(c!=1){a[2*i+1]=1;a[2*j+1]=p-1;}
        for(int l=0;l<2*d.v;++l)if(a[l]){
            if(pivot[l][l]==0){
                copy(a,a+2*d.v,pivot[l]);++rank;break;
            }
            int b=a[l],m=pivot[l][l];
            for(int u=l;u<2*d.v;++u)a[u]=(p*p+a[u]*m-b*pivot[l][u])%p;
        }
    }
    return rank==2*d.v-n;
}
static void confirm(const Disk& d,const Geometry& s) {
    unsigned pivot[24]{};
    int rank=0;
    for(int i=0;i<d.v;++i)for(int t=0;t<d.m[i];++t){
        int j=d.adj[i][t];if(j<i)continue;
        unsigned m=(d.dir[i][t]%3==0?2u:(d.dir[i][t]%3==1?1u:3u));
        unsigned row=(m<<(2*i))|(m<<(2*j));
        while(row){
            int u=__builtin_ctz(row);
            if(!pivot[u]){pivot[u]=row;++rank;break;}
            row^=pivot[u];
        }
    }
    if(rank!=2*d.v-s.n)assert(rankMod(d,s.n,101)||rankMod(d,s.n,103));
    assert(s.den==1);
    for(int i=0;i<s.n;i++)for(int l=0;l<=D;l++)
        assert(s.J[s.freevar[i]][l]==(i==l));
    const int X[]={1,0,-1,-1,0,1},Y[]={0,1,1,0,-1,-1};
    for(int l=0;l<=D;l++){
        int unit=(l==D),steps=0;
        int support[9][6],displacement[9]{},turn[9]{};
        for(int a=0;a<d.k;++a)fill(support[a],support[a]+6,unit);
        auto normal=[&](int i,int a){return X[a]*int(s.J[2*i+1][l])-Y[a]*int(s.J[2*i][l]);};
        for(int i=0;i<d.v;++i){
            for(int a=0;a<6;++a)assert(s.strict[6*i+a][l]+normal(i,a)==unit);
            for(int t=0;t<d.m[i];++t){
                int a=d.f[i][t],b=d.f[i][(t+1)%d.m[i]],c=d.dir[i][t],j=d.adj[i][t];
                int h=normal(i,c);
                int gap=(6+c-d.dir[i][(t+d.m[i]-1)%d.m[i]])%6;
                turn[a]+=3-gap;
                support[a][c]=h;
                support[b][(c+3)%6]=-h;
                if(j<0)displacement[a]=h;
                if(j>i){
                    int dx=int(s.J[2*j][l]-s.J[2*i][l]);
                    int dy=int(s.J[2*j+1][l]-s.J[2*i+1][l]);
                    int length=X[c]?dx*X[c]:dy*Y[c];
                    assert(dx==length*X[c] && dy==length*Y[c]);
                    assert(s.strict[6*d.v+steps++][l]==length);
                }
            }
        }
        assert(6*d.v+steps==s.ns);
        for(int i=0;i<d.r;i++)assert(s.arc[i][l]==unit*(3-turn[i])+displacement[i]-displacement[(i+d.r-1)%d.r]);
        for(int i=0;i<d.k;i++)for(int a=0;a<6;++a)assert(support[i][a]==s.B[i][a][l]);
    }
}
