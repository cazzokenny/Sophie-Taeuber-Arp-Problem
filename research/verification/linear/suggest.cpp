// Suggest integer combinations. Acceptance is in the Lean checker.
#include "model.hpp"
#include <thread>
using Text = string;
using Wide = __int128_t;
constexpr int M=2*V;
Text showI(Wide z){
    if(z<0)return "-"+showI(-z);
    if(z<10)return string(1,char('0'+z));
    return showI(z/10)+char('0'+z%10);
}
struct Form {
    I z[M+1]{};
    Form& plus(const Form &v,I w=1){
        for(int j=0;j<=M;j++)z[j]+=v.z[j]*w;
        return *this;
    }
    Form operator*(I w)const{Form b;return b.plus(*this,w);}
    Form operator+(const Form&v)const{Form b=*this;return b.plus(v);}
    Form operator-(const Form&v)const{Form b=*this;return b.plus(v,-1);}
};
Form var(int j){Form a;a.z[j]=1;return a;}
const Form one=var(M);
Form normD(int i,int d){return var(2*i)*(-dy[d])+var(2*i+1)*dx[d];}
struct Line {
    // type 0 ceiling j,d; 1 length i,j; 2 equality i,j;
    // 3 arc i; 4 width i,d; 5 tangent i,t,h
    int type,a,b;
    I h[6]{},T=0,U=1;
    Form form;
    void print(ostream& o,Wide w)const{
        o<<" "<<showI(w)<<" "<<type<<" "<<a;
        if(type==3)return;
        if(type!=5){o<<" "<<b;return;}
        for(I c:h)o<<" "<<c;
        o<<" "<<T<<" "<<U;
    }
};
struct FloatRow {double c,u[D],sc;};
struct Engine: Geometry {
    static constexpr int N=600;
    Line src[N],equal[24];int ne;
    L row[N]; FloatRow R[N];
    double x[D],Z[D][D],y[D];int basis[D];
    int size,pivots;
    Form bounds[K][6];int index[V][6];
    bool strict[N]{};
    bool scaled[N]{};
    L lastRow[K];
    Line lastCut[K];
    int cap=0;
    void load(const Disk &d){
        assert(init(d));cap=k==9?504:0;
        for(int t=0;t<k;t++)for(auto &f:bounds[t])f=one;
        int pos=0;
        for(int i=0;i<v;i++)for(int j=0;j<d.m[i];j++){
            index[i][j]=pos++;
            int u=d.dir[i][j],a=d.f[i][j],b=d.f[i][d.next(i,j)];
            // Match the first occurrence used by the Lean reader.
            if(bounds[a][u].z[M])bounds[a][u]=normD(i,u);
            int e=(u+3)%6;
            if(bounds[b][e].z[M])bounds[b][e]=normD(i,e);
        }
    }
    void add(Line p){
        L a=unit(D)*p.form.z[M];
        for(int j=0;j<2*v;j++)if(p.form.z[j])a=a+J[j]*p.form.z[j];
        I mx=0;for(int j=0;j<=D;j++)mx=max(mx,abs(a[j]));
        if(!mx)return;
        scaled[size]=cap && size>=n && (p.type==0 || p.type==1);
        if(scaled[size]){
            a=a*cap-unit(D);
            mx=0;for(int j=0;j<=D;j++)mx=max(mx,abs(a[j]));
        }
        assert(mx<=10000000000000000LL&&size<N);
        src[size]=p;row[size]=a;
        strict[size]=(p.type==0||p.type==1);
        auto &q=R[size++];
        q.sc=1./double(mx);q.c=q.sc*a[D];
        for(int j=0;j<n;j++)q.u[j]=q.sc*a[j];
    }
    void setup(const Disk& d,int pass){
        size=ne=pivots=0;
        memset(x,0,sizeof x);memset(Z,0,sizeof Z);
        for(int j=0;j<n;j++){
            int s=(!pass || ((pass+7)*(311*j+137))%29<14)?1:-1;
            x[j]=s;Z[j][j]=-s;y[j]=sqrt(1.2+((j+pass*5)%11));
            int i=freevar[j]/2,u=(freevar[j]%2?0:4);
            if(s<0)u=(u+3)%6;
            basis[j]=size;
            Line a{0,i,u};a.form=one-normD(i,u);add(a);
        }
        Form offset[K];int ac=0;
        for(int i=0;i<v;i++){
            for(int u=0;u<6;u++){
                Line a{0,i,u};a.form=one-normD(i,u);add(a);
            }
            for(int t=0;t<d.m[i];t++){
                int j=d.adj[i][t],u=d.dir[i][t],a=d.f[i][t];
                if(j<0){offset[a]=normD(i,u);ac++;continue;}
                if(j<i)continue;
                Line p{1,index[i][t],index[j][d.back[i][t]]};
                p.form=normD(j,(u+5)%6)-normD(i,(u+5)%6);add(p);
                p.type=2;p.form=normD(i,u)-normD(j,u);equal[ne++]=p;
            }
        }
        assert(ac==r);
        for(int i=0;i<r;i++){
            Line a{3,i,0};a.form=one*(3-d.turn[i])+offset[i]-offset[(i+r-1)%r];add(a);
        }
        for(int i=0;i<k;i++){
            Line a{5,i,0};
            for(int u=0;u<3;u++){
                Form f=bounds[i][u]+bounds[i][u+3];
                Line p{4,i,u};p.form=f*(2*k)-one*3;add(p);
                a.form.plus(f);
            }
            fill(a.h,a.h+6,1);
            a.U=1000000;a.T=sqrt(36.*a.U*a.U/k);
            assert(W(k)*a.T*a.T<=W(36)*a.U*a.U);
            a.form=a.form*a.U-one*a.T;add(a);
            for(int m=0;m<2;m++){
                Line t{5,i,0};t.U=1000000;
                t.T=sqrt(6.*t.U*t.U/k);
                assert(W(k)*t.T*t.T<=W(6)*t.U*t.U);
                t.h[m]=t.h[m+1]=t.h[(m+5)%6]=1;
                t.form=(bounds[i][m]+bounds[i][m+2]+bounds[i][m+4])*t.U-one*t.T;
                add(t);
            }
        }
    }
    // Use a sparse proposal in reduced coordinates, then cancel the
    // eliminated columns using signed copies of the original equations.
    bool emit(const int *idx,const Wide *weights,int count,Text& msg,bool cut=false){
        Wide mult[K+1],slack=0;
        assert(count<=K+1);
        for(int i=0;i<count;i++){
            mult[i]=weights[i]*(scaled[idx[i]]?cap:1);
            if(strict[idx[i]])slack+=mult[i];
        }
        Wide a[M+1]{};bool open=false;
        for(int i=0;i<count;i++)if(mult[i]){
            assert(mult[i]>0);
            open|=strict[idx[i]];
            for(int j=0;j<=M;j++)a[j]+=mult[i]*src[idx[i]].form.z[j];
        }
        int h[M][M*2]{};
        for(int i=0;i<ne;i++){
            for(int j=0;j<2*v;j++)h[i][j]=equal[i].form.z[j];
            h[i][M+i]=1;
        }
        Wide coef[M]{};
        int l=0;
        for(int j=0;j<2*v;j++){
            int p=l;
            while(p<ne&&!h[p][j])p++;
            if(p==ne)continue;
            if(p!=l)swap(h[p],h[l]);
            int s=h[l][j];
            if(s!=1&&s!=-1)return false;
            for(int t=j;t<M+ne;t++)h[l][t]*=s;
            for(int i=l+1;i<ne;i++)if(int b=h[i][j])
                for(int t=j;t<M+ne;t++)h[i][t]-=b*h[l][t];
            Wide w=a[j];
            for(int t=j;t<2*v;t++)a[t]-=w*h[l][t];
            for(int t=0;t<ne;t++)coef[t]-=w*h[l][M+t];
            l++;
        }
        Wide u=a[M];
        for(int j=0;j<2*v;j++)if(a[j]){
            open=true;u+=a[j]>0?a[j]:-a[j];
        }
        if(!cut) {
            if(cap){
                if(a[M]>=slack||cap*u>=slack+u-a[M])return false;
            } else if(u>0 || (u==0&&!open))return false;
        }
        ostringstream z;
        int total=0;
        for(int i=0;i<count;i++)if(mult[i]){src[idx[i]].print(z,mult[i]);total++;}
        for(int i=0;i<ne;i++)if(coef[i]){equal[i].print(z,coef[i]);total++;}
        msg=to_string(total)+z.str();
        return true;
    }
    bool contradiction(int q,double* w,Text& msg){
        int idx[D+1],count=1;long double c[D+1];
        idx[0]=q;c[0]=R[q].sc;
        for(int i=0;i<n;i++)if(w[i]<-1.e-13){
            idx[count]=basis[i];c[count++]=-w[i]*R[basis[i]].sc;
        }
        Wide mult[D+1];
        long double high=0;
        for(int i=0;i<count;i++)high=max(high,c[i]/R[idx[i]].sc);
        for(long double den:{1.e6L,1.e12L,1.e20L,1.e26L}){
            Wide s=0;
            for(int i=0;i<count;i++) {
                mult[i]=Wide(den*c[i]/high+0.5L);
                assert(mult[i]>=0);
            }
            for(int j=0;j<=D;j++){
                Wide a=0;for(int i=0;i<count;i++)a+=mult[i]*row[idx[i]][j];
                s+=(j==D||a>=0)?a:-a;
            }
            if(s<=0&&emit(idx,mult,count,msg))return true;
        }
        return false;
    }
    int lp(Text& msg){
        for(;pivots<225;pivots++){
            double lo=-2.e-11;int q=-1;
            for(int i=0;i<size;i++){
                double t=R[i].c;
                for(int j=0;j<n;j++)t+=R[i].u[j]*x[j];
                if(t<lo){lo=t;q=i;}
            }
            if(q<0)return 0;
            double w[D]{};int p=-1;double ratio=1.e100;
            for(int i=0;i<n;i++){
                for(int j=0;j<n;j++)w[i]+=R[q].u[j]*Z[i][j];
                if(w[i]>1e-10 && y[i]<w[i]*ratio){p=i;ratio=y[i]/w[i];}
            }
            if(p<0)return contradiction(q,w,msg)?1:-1;
            basis[p]=q;
            for(int j=0;j<n;j++){Z[p][j]/=w[p];x[j]-=lo*Z[p][j];}
            for(int i=0;i<n;i++)if(i!=p){
                for(int j=0;j<n;j++)Z[i][j]-=w[i]*Z[p][j];
                y[i]=max(0.,y[i]-w[i]*ratio);
            }
            y[p]=ratio;
        }
        return -2;
    }
    static Wide floorDiv(Wide c,Wide v){
        assert(v>0);
        return c/v-(c<0&&c%v!=0);
    }
    // A pair encloses one free coordinate by integer endpoints.
    // Find a short list of pairs whose empty intervals cover all 168 sides.
    int project(Text& msg){
        constexpr I S=10000000,U=1000000;
        double A[K][D],Q[D][D+K]={};
        for(int i=0;i<k;i++)for(int j=0;j<n;j++)A[i][j]=double(lastRow[i][j])/(U*S);
        for(int i=0;i<n;i++)for(int b=0;b<k;b++){
            for(int j=0;j<n;j++)Q[i][j]+=A[b][i]*A[b][j];
            Q[i][n+b]=A[b][i];
        }
        for(int i=0;i<n;i++){
            int p=i;
            for(int j=i+1;j<n;j++)if(abs(Q[j][i])>abs(Q[p][i]))p=j;
            if(!(abs(Q[p][i])>1.e-15))return -1;
            if(p!=i)swap(Q[p],Q[i]);
            double w=Q[i][i];for(int j=i;j<n+k;j++)Q[i][j]/=w;
            for(int l=0;l<n;l++)if(l!=i){
                double f=Q[l][i];
                for(int j=i;j<n+k;j++)Q[l][j]-=f*Q[i][j];
            }
        }
        Wide weights[D][2][K]{};
        bitset<168> valid[D];
        bitset<168> common;common.set();
        for(int j=0;j<n;j++){
            const double* t=Q[j]+n;
            double lo=*min_element(t,t+k),hi=*max_element(t,t+k);
            if(!(hi>lo))return -1;
            double scale=1.e16/(hi-lo);
            Wide a[2][D+1]{};
            for(int u=0;u<2;u++)for(int i=0;i<k;i++){
                double w=scale*(u?hi-t[i]:t[i]-lo);
                if(!(w>=0&&w<2.e16))return -1;
                Wide m=weights[j][u][i]=llround(w);
                for(int l=0;l<=D;l++)a[u][l]+=m*lastRow[i][l];
            }
            Wide c[2]{};
            for(int u=0;u<2;u++)for(int l=0;l<n;l++)if(l!=j)
                c[u]+=a[u][l]<0?-a[u][l]:a[u][l];
            if(a[0][j]<=0||a[1][j]>=0)return -1;
            for(int s=3;s<=cap;s+=3){
                Wide lower=-floorDiv(a[0][D]*s+c[0]*(s-1),a[0][j]);
                Wide upper=floorDiv(a[1][D]*s+c[1]*(s-1),-a[1][j]);
                if(lower<=upper)valid[j].set(s/3-1);
            }
            common&=valid[j];
            if(!common.any()){
                int id[K];
                for(int l=0;l<k;l++){
                    id[l]=N-1-l;
                    src[id[l]]=lastCut[l];scaled[id[l]]=false;strict[id[l]]=false;
                }
                vector<int> chosen;
                bitset<168> left;left.set();
                while(left.any()){
                    int best=-1,keep=left.count();
                    for(int i=0;i<=j;i++){
                        int nt=(valid[i]&left).count();
                        if(nt<keep){keep=nt;best=i;}
                    }
                    assert(best>=0);
                    chosen.push_back(best);left&=valid[best];
                }
                ostringstream out;
                out<<-int(chosen.size());
                for(int i:chosen){
                    out<<" "<<freevar[i];
                    for(int u=0;u<2;u++){
                        Text tmp;
                        if(!emit(id,weights[i][u],k,tmp,true))return -1;
                        out<<" "<<tmp;
                    }
                }
                msg=out.str();return 1;
            }
        }
        return 0;
    }
    int run(const Disk &d,int pass,Text &msg){
        setup(d,pass);
        constexpr I S=10000000,U=1000000;
        for(int step=0;step<45;step++){
            int code=lp(msg);if(code)return code;
            int before=size;double err=0;
            for(int j=0;j<n;j++)if(!(abs(x[j])<1.001))return -3;
            for(int i=0;i<k;i++){
                I a[6];Line p{5,i,0};
                for(int t=0;t<6;t++)a[t]=llround(S*B[i][t].value(x));
                for(int t=0;t<6;t++)p.h[t]=min(a[t],a[(t+1)%6]+a[(t+5)%6]);
                I area=0;L test{};
                for(int t=0;t<6;t++){
                    I len=p.h[(t+1)%6]+p.h[(t+5)%6]-p.h[t];
                    if(len<0||len>3*S)return -4;
                    test=test+B[i][t]*len;p.form.plus(bounds[i][t],len);area+=len*p.h[t];
                }
                if(area<=0)return -5;
                Wide target=W(6)*area*U*U/k;
                I b=sqrt((long double)target);
                while(W(b)*b>target)b--;
                while(W(b+1)*(b+1)<=target)b++;
                double val=(test*U-unit(D)*b).value(x);
                p.form=p.form*U-one*b;p.T=b;p.U=U;
                if(cap){
                    lastRow[i]=test*U-unit(D)*b;lastCut[i]=p;
                    err=max(err,abs(double(3*area-2*S*S)/(3*S*S)));
                }
                if(val< -1.)add(p);
            }
            if(cap && err<0.0004 && project(msg)>0)return 1;
            if(size==before)return -6;
        }
        return -7;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    if(argc!=4)return 2;
    ifstream words(argv[1]),data(argv[2]);ofstream dst(argv[3]);
    if(!words||!data||!dst)return 3;
    string line;
    int serial=0;long sum=0,left=0;
    Engine run;
    while(getline(words,line)){
        istringstream h(line);Disk d{};
        h>>d.k>>d.r;string w;vector<string> f;
        while(h>>w)f.push_back(w);
        reverse(f.begin(),f.end());d.v=f.size();
        assert(0<d.v&&d.v<=V);
        for(int i=0;i<d.v;i++){
            d.m[i]=f[i].size();
            for(int j=0;j<d.m[i];j++)d.f[i][j]=f[i][j]-'0';
        }
        d.prepare();int n;data>>n;assert(data);
        dst<<n<<'\n';
        int missed=0;
        for(int row=0;row<n;row++){
            string code;data>>code;int cursor=0;
            memset(d.turn,0,sizeof d.turn);
            for(int i=d.v-1;i>=0;i--){
                for(int j=0;j<d.m[i];j++){
                    d.ang[i][j]=code.at(cursor++)-'0';d.turn[d.f[i][j]]+=3-d.ang[i][j];
                }
                for(int j=0;j<d.m[i];j++)d.dir[i][j]=code.at(cursor++)-'0';
            }
            assert(int(code.size())==cursor);
            run.load(d);Text msg;
            int result=run.run(d,0,msg);
            for(int pass=1;pass<=4&&result<0&&result!=-6;pass++)result=run.run(d,pass,msg);
            // Unresolved inputs are retained.
            if(result==1)dst<<msg<<'\n';
            else {dst<<"0\n";missed++;}
        }
        cerr<<serial++<<" "<<d.k<<" "<<d.r<<" "<<n<<" "<<n-missed<<" "<<missed<<'\n';
        sum+=n;left+=missed;
    }
    cerr<<"overall "<<sum<<" "<<sum-left<<" "<<left<<'\n';
    assert(!(data>>line)&&dst);
}
