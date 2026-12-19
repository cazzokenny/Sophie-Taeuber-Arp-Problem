#pragma once
#include "model.hpp"
// Bound on the unscaled side, including the endpoint. No density tests.
constexpr int LIMIT=504;
using Pt=pair<int,int>;
vector<Pt> grid;
void init_grid(){
    for(int q=3;q<=LIMIT;q+=3)for(int p=1-q;p<q;p++){
        int g=gcd(p,q);grid.emplace_back(p/g,q/g);
    }
    sort(grid.begin(),grid.end(),[](Pt a,Pt b){return a.first*b.second<b.first*a.second;});
    grid.erase(unique(grid.begin(),grid.end()),grid.end());
}
struct Wide{
    W a[D+1]{};
    void add(const L& r,I w){
        assert(w>=0&&w<=20000000000000000LL);
        for(int j=0;j<=D;j++)a[j]+=W(w)*r[j];
    }
    W constant(int skip=-1)const{
        W w=a[D];for(int i=0;i<D;i++)if(i!=skip)w+=a[i]>=0?a[i]:-a[i];return w;
    }
    int limit(int j,int sign)const{
        W c=constant(j),w=a[j];
        if(sign*w<=0)return sign==1?0:grid.size();
        // lower_bound and upper_bound respectively, using integer products
        int l=0,h=grid.size();
        while(l<h){
            int m=(l+h)/2;auto [p,q]=grid[m];W z=c*q+w*p;
            if((sign>0)?z<0:z>=0)l=m+1;else h=m;
        }
        return l;
    }
};
struct Vec{double u[D],b;double operator()(const double*x)const{
    double z=b;for(int j=0;j<D;j++)z+=u[j]*x[j];return z;
}};
inline double dot(const double* a,const double*b){
    double z=0;for(int j=0;j<D;j++)z+=a[j]*b[j];return z;
}
struct Solver:Geometry{
    static constexpr int N=800;
    L row[N]; Vec R[N];double sc[N];
    double x[D],Z[D][D],y[D];int basis[D];
    int size,pivots,steps,guess;Pt value[D];
    void add(L a){
        I mx=0;for(int j=0;j<=D;j++) mx=max(mx,abs(a[j]));
        if(!mx)return;
        assert(mx<=10000000000000000LL&&size<N);
        double scale=1.0/double(mx);
        sc[size]=scale;
        row[size]=a;
        for(int j=0;j<D;j++)R[size].u[j]=a[j]*scale;
        R[size].b=a[D]*scale;size++;
    }
    void setup(int pass){
        size=0;steps=pivots=0;guess=0;
        memset(x,0,sizeof x);memset(Z,0,sizeof Z);
        for(int j=0;j<n;j++){
            int s=(!pass || ((pass+7)*(311*j+137))%29<14)?1:-1;
            x[j]=s;Z[j][j]=-s;y[j]=sqrt(1.2+((j+pass*5)%11));
            basis[j]=size;add(unit(D)-unit(j)*s);
        }
        assert(den==1);
        for(int j=0;j<ns;j++)add(strict[j]*LIMIT-unit(D));
        for(int j=0;j<r;j++)add(arc[j]);
        for(int i=0;i<k;i++){
            L p{};
            for(int t=0;t<3;t++){
                L w=B[i][t]+B[i][t+3];
                p=p+w;
                add(w*6-unit(D)*weight[i]);
            }
            add(p-unit(D)*(weight[i]==5?4:2));
        }
    }
    // Only an integer sum of valid inequalities can certify rejection.
    bool impossible(int q,double* w){
        double z=1;
        for(int i=0;i<n;i++)z=max(z,-w[i]);
        long double f=1.e26L/z;
        Wide sum;
        auto take = [&](int id,double c){
            long double h=f*c*sc[id];
            if(!(h>=0 && h<2.e26L))abort();
            W mult=W(h+0.5L);
            for(int j=0;j<=D;j++){
                assert(W(abs(row[id][j]))<=W(100000000000000LL)*100000000000000LL/max(W(1),mult));
                sum.a[j]+=mult*row[id][j];
            }
        };
        take(q,1);
        for(int i=0;i<n;i++)if(w[i]<0)take(basis[i],-w[i]);
        return sum.constant()<0;
    }
    // A floating-point dual simplex is only a source of suggestions.
    // Status 1 can be returned only by the integer test in impossible().
    int lp(){
        for(;pivots<220;pivots++){
            double minval=-2.e-11;int q=-1;
            for(int i=0;i<size;i++){
                double t=R[i](x);if(t<minval){minval=t;q=i;}
            }
            if(q<0)return 0;
            double w[D];int k=-1;double ratio=1.e100;
            for(int i=0;i<n;i++){
                w[i]=dot(R[q].u,Z[i]);
                if(w[i]>1e-10 && y[i]<w[i]*ratio){k=i;ratio=y[i]/w[i];}
            }
            if(k<0)return impossible(q,w)?1:-1;
            basis[k]=q;
            for(int j=0;j<D;j++){Z[k][j]/=w[k];x[j]-=minval*Z[k][j];}
            for(int i=0;i<n;i++)if(i!=k){
                for(int j=0;j<D;j++)Z[i][j]-=w[i]*Z[k][j];
                y[i]=max(0.,y[i]-w[i]*ratio);
            }
            y[k]=ratio;
        }
        return -2;
    }
    static constexpr I S=10000000,U=1000000;
    L tangent[K];
    // Any integer h with C h >= 0 and h^t C h > 0 yields a valid row.
    bool cuts(double& err){
        err=0;
        for(int j=0;j<n;j++)if(!(abs(x[j])<1.001))return false;
        for(int i=0;i<k;i++){
            I a[6],h[6];
            for(int t=0;t<6;t++){a[t]=llround(S*B[i][t].value(x));assert(abs(a[t])<=100*S);}
            for(int t=0;t<6;t++)h[t]=min(a[t],a[(t+1)%6]+a[(t+5)%6]);
            I area=0;L p{};
            for(int t=0;t<6;t++){
                I l=h[(t+1)%6]+h[(t+5)%6]-h[t];
                if(l<0||l>3*S)return false;
                p=p+B[i][t]*l;area+=l*h[t];
            }
            if(area<=0)return false;
            W target=W(2)*area*weight[i]*U*U/3;
            I b=sqrt((long double)target);assert(b>=0 && b<1000*U*S);
            while(W(b)*b>target)b--;
            while(W(b+1)*(b+1)<=target)b++;
            tangent[i]=p*U-unit(D)*b;
            assert(W(b)*b<=target&&W(b+1)*(b+1)>target);
            for(I c:tangent[i].a)assert(abs(c)<=10000000000000000LL);
            err=max(err,abs(double(3*area-2*weight[i]*S*S)/(3*S*S)));
        }
        return true;
    }
    int project(){
        // Numerically choose nonnegative combinations approximating +/- coordinate axes.
        double A[K][D],Z[D][D+K]={};
        for(int i=0;i<k;i++)for(int j=0;j<n;j++)A[i][j]=double(tangent[i][j])/(U*S);
        for(int i=0;i<n;i++)for(int l=0;l<k;l++){
            for(int j=0;j<n;j++)Z[i][j]+=A[l][i]*A[l][j];
            Z[i][n+l]=A[l][i];
        }
        for(int i=0;i<n;i++){
            int p=i;
            for(int j=i+1;j<n;j++)if(abs(Z[j][i])>abs(Z[p][i]))p=j;
            if(!(abs(Z[p][i])>1.e-15))return -1;
            if(p!=i)swap(Z[p],Z[i]);
            double w=Z[i][i];for(int j=i;j<n+k;j++)Z[i][j]/=w;
            for(int u=0;u<n;u++)if(u!=i){
                double f=Z[u][i];for(int j=i;j<n+k;j++)Z[u][j]-=f*Z[i][j];
            }
        }
        int denom=3;bool all=true;
        for(int j=0;j<n;j++){
            const double* t=Z[j]+n;
            double lo=*min_element(t,t+k),hi=*max_element(t,t+k);
            if(!(hi>lo))return -1;
            Wide pos,neg;
            double w=1.e16/(hi-lo);
            for(int i=0;i<k;i++){
                assert(w*(t[i]-lo)>=0 && w*(t[i]-lo)<2e16);
                assert(w*(hi-t[i])>=0 && w*(hi-t[i])<2e16);
                pos.add(tangent[i],llround(w*(t[i]-lo)));
                neg.add(tangent[i],llround(w*(hi-t[i])));
            }
            int s=pos.limit(j,1),e=neg.limit(j,-1);
            if(s>=e)return 2;
            if(e-s==1){
                value[j]=grid[s];denom=lcm(denom,grid[s].second);
                if(denom>LIMIT)return 3;
            }else all=false;
        }
        if(!all)return -1;
        guess=denom;
        return 4;
    }
    int run(int pass=0){
        setup(pass);
        for(;steps<42;steps++){
            int code=lp();
            if(code)return code;
            double err;
            if(!cuts(err))return -3;
            if(err<0.0004){
                int p=project();if(p>0)return p;
            }
            int before=size;
            for(int i=0;i<k;i++)if(tangent[i].value(x)<-1.)add(tangent[i]);
            if(size==before)return -4;
        }
        return -5;
    }
};
