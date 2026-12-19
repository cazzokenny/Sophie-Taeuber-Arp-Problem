#pragma once
#include "shape.hpp"
using I=long long;
using W=__int128_t;
constexpr int D=8;
// a[0:D] are variable coefficients, a[D] the constant.
struct L{
    I a[D+1];
    I& operator[](int i){return a[i];}
    const I& operator[](int i)const{return a[i];}
    L operator+(const L& y)const{L z;for(int i=0;i<=D;i++)z[i]=a[i]+y[i];return z;}
    L operator-(const L& y)const{L z;for(int i=0;i<=D;i++)z[i]=a[i]-y[i];return z;}
    L operator*(I y)const{L z;for(int i=0;i<=D;i++)z[i]=a[i]*y;return z;}
    double value(const double *x)const{
        double b=a[D];for(int i=0;i<D;i++)b+=a[i]*x[i];return b;
    }
};
L unit(int i){L t{};t[i]=1;return t;}
constexpr int dx[]={1,0,-1,-1,0,1},dy[]={0,1,1,0,-1,-1};
struct Geometry{
    L B[K][6],strict[100],arc[9],J[2*V];
    int den,n,ns,k,r,v,freevar[D];
    int weight[K];
    bool init(const Disk& d,int heavy=-1){
        v=d.v;k=d.k;r=d.r;
        // Only equations for internal interfaces enter row reduction.
        int A[18][24]={};int m=0;
        for(int i=0;i<v;i++)for(int t=0;t<d.m[i];t++){
            int j=d.adj[i][t],u=d.dir[i][t];if(j<i)continue;assert(j!=i&&m<18);
            A[m][2*i]=-dy[u];A[m][2*j]=dy[u];A[m][2*i+1]=dx[u];A[m][2*j+1]=-dx[u];
            m++;
        }
        assert(m==v+k-r-1);
        int rank=0,piv[18],len=2*v;
        n=0;
        for(int j=0;j<len;j++){
            int id=-1;
            for(int i=rank;i<m;i++)if(A[i][j]!=0){id=i;if(abs(A[i][j])==1)break;}
            if(id<0){if(n>=D)return false;freevar[n++]=j;continue;}
            swap(A[id],A[rank]);
            if(A[rank][j]<0)for(int l=0;l<len;l++)A[rank][l]*=-1;
            int p=A[rank][j];
            for(int i=0;i<m;i++)if(i!=rank&&A[i][j]){
                int a=A[i][j];
                if(p==1){
                    for(int l=0;l<len;l++){
                        I z=A[i][l]-I(a)*A[rank][l];
                        assert(abs(z)<10000000);A[i][l]=z;
                    }
                }
                else{
                    long long g=0;
                    for(int l=0;l<len;l++){
                        long long z=(long long)A[i][l]*p-(long long)a*A[rank][l];
                        assert(abs(z)<10000000);g=gcd(g,z);A[i][l]=z;
                    }
                    if(g>1)for(int l=0;l<len;l++)A[i][l]/=g;
                }
            }
            piv[rank++]=j;
        }
        den=1;
        for(int i=0;i<rank;i++){
            int p=A[i][piv[i]];assert(p>0&&p<100);
            den=lcm(den,p);assert(den<=100);
        }
        for(int j=0;j<n;j++)J[freevar[j]]=unit(j)*den;
        for(int i=0;i<rank;i++){
            int p=piv[i];L z{};
            for(int j=0;j<n;j++)z[j]=-A[i][freevar[j]]*(den/A[i][p]);
            J[p]=z;
        }
        assert(n>=1 && n<=k-1);
        assert(den==1);
        for(int i=0;i<len;i++)for(I a:J[i].a)assert(abs(a)<=4);
        // Verify the parametrization on the original equations below.
        L one=unit(D)*den;
        for(int j=0;j<k;j++){
            weight[j]=(j==heavy?5:1);
            for(auto& z:B[j])z=one;
        }
        ns=0;
        L side[V][6];
        for(int i=0;i<v;i++){
            L x=J[2*i],y=J[2*i+1];
            side[i][0]=y;side[i][1]=x*(-1);side[i][2]=(x+y)*(-1);
            for(int j=0;j<3;j++)side[i][j+3]=side[i][j]*(-1);
            for(L& q:side[i])strict[ns++]=one-q;
        }
        L disp[K]{};
        for(int i=0;i<v;i++)for(int t=0;t<d.m[i];t++){
            int j=d.adj[i][t],u=d.dir[i][t],a=d.f[i][t],b=d.f[i][d.next(i,t)];
            B[a][u]=side[i][u];
            B[b][(u+3)%6]=side[i][(u+3)%6];
            if(j<0)disp[a]=side[i][u];
            if(j>i){
                L diff=side[i][u]-side[j][u];for(I a:diff.a)assert(a==0);
                strict[ns++]=side[j][(u+5)%6]-side[i][(u+5)%6];
            }
        }
        for(int a=0;a<r;a++)arc[a]=disp[a]-disp[(a+r-1)%r]+one*(3-d.turn[a]);
        return true;
    }
};
