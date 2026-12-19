// Witness replay, with integer coefficients and explicit exponent tuples.
// Compile with c++ -O3 -std=c++17 -fopenmp fastgen.cpp -lgmpxx -lgmp -o fastgen
#include <algorithm>
#include <array>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
void check(bool ok,const char* error){if(!ok) throw runtime_error(error);}

struct Mon {
    array<int,7> e{};
    int degree=0;
    void bump(int i,int t) {
        e[i]+=t; degree+=t;
        check(e[i]>=0 && degree<200,"invalid monomial");
    }
    bool operator<(const Mon& v) const { // greatest first in graded reverse lexicographic order
        if(degree!=v.degree) return degree>v.degree;
        for(int i=6;i>=0;--i) if(e[i]!=v.e[i])return e[i]<v.e[i];
        return false;
    }
};
Mon operator+(Mon a,const Mon& b) {
    for(int i=0;i<7;i++)a.e[i]+=b.e[i];
    a.degree+=b.degree; check(a.degree<200,"degree");return a;
}
bool divides_monomial(const Mon& a,const Mon& b) {
    for(int i=0;i<7;i++)if(a.e[i]>b.e[i])return false;
    return true;
}
Mon quotient(Mon a,const Mon& b) {
    check(divides_monomial(b,a),"monomial division");
    for(int i=0;i<7;i++)a.e[i]-=b.e[i];
    a.degree-=b.degree;return a;
}
using Poly=map<Mon,Z>;
using Basis=vector<Poly>;
const Mon& lm(const Poly& f){check(!f.empty(),"zero relation");return f.begin()->first;}
const Z& lc(const Poly& f){return f.begin()->second;}
void normalize(Poly& f) {
    if(f.empty())return;
    Z g=0;
    for(const auto& [m,c]:f){
        mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),c.get_mpz_t());
        if(g==1)break;
    }
    if(lc(f)<0) g=-g;
    if(g!=1) for(auto& [m,c]:f) c/=g;
}
void accumulate(Poly& a,const Poly& b,const Z& factor,const Mon& shift){
    for(const auto& [m,c]:b) {
        auto it=a.try_emplace(m+shift,0).first;
        it->second+=c*factor;
        if(it->second==0)a.erase(it);
    }
}
Poly pair_relation(const Poly& a,const Poly& b){
    Mon common;
    for(int i=0;i<7;i++)common.bump(i,max(lm(a).e[i],lm(b).e[i]));
    Poly h;
    accumulate(h,a,lc(b),quotient(common,lm(a)));
    accumulate(h,b,-lc(a),quotient(common,lm(b)));
    normalize(h);return h;
}
int divisor(const Basis& F,const Mon& t){
    for(int i=int(F.size())-1;i>=0;i--)if(divides_monomial(lm(F[i]),t))return i;
    return -1;
}
void reduce_poly(Poly& a,const Basis& F){
    int steps=0;
    auto it=a.begin();
    while(it!=a.end()){
        int j=divisor(F,it->first);
        if(j<0){++it;continue;}
        const auto& f=F[j];
        Mon t=it->first,shift=quotient(t,lm(f));
        Z c=it->second,b=lc(f);
        Z g;mpz_gcd(g.get_mpz_t(),c.get_mpz_t(),b.get_mpz_t());
        c/=g;b/=g;
        if(b!=1) for(auto& el:a)el.second*=b;
        accumulate(a,f,-c,shift);
        check(!a.count(t),"term not cancelled");
        if(++steps%5==0 && !a.empty() && mpz_sizeinbase(lc(a).get_mpz_t(),2)>100)normalize(a);
        it=a.lower_bound(t);
    }
    normalize(a);check(!a.empty(),"redundant relation");
}

int res(const Z& z,int p){return int(mpz_fdiv_ui(z.get_mpz_t(),p));}
int inverse(int x,int p){
    for(int u=1;u<p;u++)if((x*u)%p==1)return u;
    throw runtime_error("nonunit leading coefficient");
}
void univariate(const Poly& f,int p){
    const Mon& m=lm(f);
    int v=0;
    while(v<7 && m.e[v]==0)++v;
    check(v<7 && res(lc(f),p)!=0,"univariate lead");
    vector<int> a(m.degree+1,0);
    for(const auto& [t,c]:f) {
        check(t.degree==t.e[v],"not univariate");a[t.degree]=res(c,p);
    }
    for(int x=0;x<p;x++){
        int y=0;
        for(int i=m.degree;i>=0;--i)y=(x*y+a[i])%p;
        check(y!=0,"modular root");
    }
}

using Matrix=vector<vector<int>>;
bool invertible(Matrix A,int lambda,int p) {
    int k=A.size();
    for(int i=0;i<k;i++)A[i][i]=(A[i][i]+p-lambda)%p;
    for(int j=0;j<k;++j){
        int s=j;
        while(s<k && A[s][j]==0)s++;
        if(s==k)return false;
        swap(A[s],A[j]);
        int a=inverse(A[j][j],p);
        for(int u=j+1;u<k;u++)if(A[u][j]){
            int t=(p-A[u][j])*a%p;
            for(int v=j;v<k;v++)A[u][v]=(A[u][v]+t*A[j][v])%p;
        }
    }
    return true;
}
void matrix_test(const Basis& F,int n,int p){
    vector<Mon>B(1);
    set<Mon>seen{Mon{}};
    for(size_t i=0;i<B.size();i++)for(int d=0;d<n;d++){
        Mon m=B[i];m.bump(d,1);
        if(seen.insert(m).second && divisor(F,m)<0)B.push_back(m);
        check(B.size()<=200,"nonfinite or large staircase");
    }
    int k=B.size();
    // The rational reductions are computed modulo p. Every division
    // checks its divisor first. A failed division rejects the witness.
    map<Mon,vector<int>> rows;
    for(int i=0;i<k;i++){
        vector<int> v(k);v[i]=1;rows.emplace(B[i],move(v));
    }
    auto expand=[&](auto&& self,const Mon& t)->const vector<int>&{
        auto found=rows.find(t);
        if(found!=rows.end()) return found->second;
        int i=divisor(F,t);check(i>=0,"missing standard term");
        const Poly& h=F[i];Mon extra=quotient(t,lm(h));
        int u=p-inverse(res(lc(h),p),p);
        vector<int> w(k);
        for(auto it=next(h.begin());it!=h.end();++it){
            Mon sub=it->first+extra;
            check(t<sub,"not a descending reduction");
            const auto& source=self(self,sub);
            int q=(res(it->second,p)*u)%p;
            for(int l=0;l<k;l++)w[l]=(w[l]+q*source[l])%p;
        }
        return rows.emplace(t,move(w)).first->second;
    };
    Matrix A;
    for(Mon m:B){m.bump(n-1,1);A.push_back(expand(expand,m));}
    // Check every putative eigenvalue by a separate row reduction.
    for(int y=0;y<p;y++)check(invertible(A,y,p),"residue eigenvalue");
}
// An affine form H known to be strictly positive is forced to satisfy
// product_i f_i(H)=0. Each factor excludes positive rational arguments.
void positive_test(const Basis& F, int n, istream& in) {
    vector<Z> H(n+1);
    for(auto& a:H)check(bool(in>>a),"strict affine form");
    int count;
    check(bool(in>>count)&&count>=1&&count<100,"factor count");
    vector<Z> poly{1};  // descending powers
    for(int k=0;k<count;k++){
        int p,d;
        check(bool(in>>p>>d)&&d>0&&d<=100,"factor header");
        vector<Z> a(d+1);
        for(auto& z:a)check(bool(in>>z),"factor coefficient");
        if(p==0){
            check(d==1 && a[0]>0 && a[1]>=0,"positive linear factor");
        }else{
            check(p>=2&&p<=1024 && res(a[0],p)!=0,"bad prime or lead");
            for(int i=2;i*i<=p;i++)check(p%i!=0,"composite");
            for(int t=0;t<p;t++){
                int y=0;
                for(const auto& z:a)y=(y*t+res(z,p))%p;
                check(y!=0,"factor has a residue root");
            }
        }
        vector<Z> prod(poly.size()+d);
        for(size_t i=0;i<poly.size();i++)
            for(int j=0;j<=d;++j)prod[i+j]+=poly[i]*a[j];
        poly.swap(prod);
    }
    // Evaluate by Horner's rule. Each division subtracts a multiple of
    // a verified relation over Q, preserving evaluation at every solution.
    using RationalPoly=map<Mon,mpq_class>;
    RationalPoly a;
    for(const Z& c:poly){
        RationalPoly tmp;
        tmp[Mon{}]=c;
        for(const auto& [m,b]:a)for(int i=0;i<=n;i++)if(H[i]!=0){
            Mon t=m;if(i<n)t.bump(i,1);
            tmp[t]+=b*H[i];
        }
        a.clear();
        while(!tmp.empty()){
            auto [m,b]=*tmp.begin();
            tmp.erase(tmp.begin());
            if(b==0)continue;
            int idx=divisor(F,m);
            if(idx<0){a.emplace(m,b);continue;}
            const Poly& f=F[idx];
            Mon u=quotient(m,lm(f));
            b/=lc(f);
            for(auto it=next(f.begin());it!=f.end();++it)
                tmp[it->first+u]-=b*it->second;
        }
    }
    check(a.empty(),"affine polynomial did not reduce to zero");
}

#include <cstdint>
// Generate a primitive univariate consequence. All proposed identities
// are subsequently replayed over the integers by the Lean checker.
using U = uint32_t;
using V64 = uint64_t;
using Row = vector<U>;
U reduce(const Z& c,U p){return mpz_fdiv_ui(c.get_mpz_t(),p);}
U inv(U x,U p){
    check(x>0,"nonunit");
    U z=1;
    for(U d=p-2;d;d/=2){
        if(d&1)z=V64(z)*x%p;
        x=V64(x)*x%p;
    }
    return z;
}
struct Action{
    vector<Mon>B;
    vector<pair<int,vector<int>>> rec;
    vector<int> id;
    const Basis& F;
    Action(const Basis& f,int n):B(1),F(f){
        map<Mon,int> a{{Mon{},0}};
        for(int i=0;i<int(B.size());i++)for(int j=0;j<n;j++){
            Mon m=B[i];m.bump(j,1);
            if(a.count(m)||divisor(F,m)>=0)continue;
            a[m]=B.size();B.push_back(m);check(B.size()<201,"basis");
        }
        auto code=[&](auto&& self,Mon m)->int{
            if(a.count(m))return a.at(m);
            int j=divisor(F,m);check(j>=0,"missing");
            auto& h=F[j]; Mon z=quotient(m,lm(h));vector<int> deps;
            for(auto u=next(h.begin());u!=h.end();u++)deps.push_back(self(self,u->first+z));
            int pos=B.size()+rec.size();a[m]=pos;
            rec.emplace_back(j,move(deps));return pos;
        };
        for(Mon t:B){t.bump(n-1,1);id.push_back(code(code,t));}
    }
    Row polynomial(U p)const{
        int n=B.size();
        vector<Row> factors(F.size());
        vector<U> W(n*(n+rec.size()));
        for(int i=0;i<n;i++)W[i*n+i]=1;
        int k=n;
        for(const auto& [j,deps]:rec){
            auto& v=factors[j];
            if(v.empty()){
                U base=reduce(lc(F[j]),p);if(!base)return {};
                U b=p-inv(base,p);
                for(auto it=next(F[j].begin());it!=F[j].end();it++)v.push_back(V64(b)*reduce(it->second,p)%p);
            }
            V64 s[202]={};
            for(int i=0;i<int(v.size());i++)if(v[i]){
                U* q=&W[deps[i]*n];
                for(int j=0;j<n;j++)s[j]+=V64(v[i])*q[j];
            }
            for(int t=0;t<n;t++)W[k*n+t]=s[t]%p;
            k++;
        }
        vector<Row> E(n);
        Row w(n);w[0]=1;
        for(int d=0;d<=n;d++){
            Row r(n+d+1);
            copy(w.begin(),w.end(),r.begin());r.back()=1;
            bool zero=true;
            for(int i=0;i<n;i++)if(r[i]){
                if(E[i].empty()){
                    U scale=inv(r[i],p);
                    for(size_t j=i;j<r.size();j++)r[j]=V64(scale)*r[j]%p;
                    E[i]=move(r);zero=false;break;
                }
                U f=p-r[i];
                for(size_t j=i;j<E[i].size();j++)r[j]=(r[j]+V64(f)*E[i][j])%p;
            }
            if(zero)return Row(r.begin()+n,r.end());
            V64 z[202]={};
            for(int i=0;i<n;i++)if(w[i]){
                U* h=&W[id[i]*n];
                for(int j=0;j<n;j++)z[j]+=V64(w[i])*h[j];
            }
            for(int j=0;j<n;j++)w[j]=z[j]%p;
        }
        throw runtime_error("recurrence");
    }
};
vector<U> moduli(){
    Z a=240000000;
    vector<U> ps;
    for(int i=0;i<650;i++){
        mpz_nextprime(a.get_mpz_t(),a.get_mpz_t());ps.push_back(a.get_ui());
    }
    return ps;
}
bool recover(const vector<Z>& f,const Z& M,vector<Z>& a){
    Z cap=1;cap<<=(mpz_sizeinbase(M.get_mpz_t(),2)-16)/2;
    Z den=1;
    a.clear();
    for(auto t=f.rbegin();t!=f.rend();++t){
        Z u=(*t)*den%M;
        if(u>M/2)u-=M;
        if(abs(u)>cap){
            Z b=1,g=M,h=0,q,s;
            if(u<0)u+=M;
            while(u>cap){
                mpz_fdiv_qr(q.get_mpz_t(),s.get_mpz_t(),g.get_mpz_t(),u.get_mpz_t());
                g=u;u=s;s=h-q*b;h=b;b=s;
            }
            if(b<0){b=-b;u=-u;}
            if(!u||den*b>cap)return false;
            den*=b;
            for(Z& c:a)c*=b;
        }
        a.push_back(u);
    }
    if(any_of(a.begin(),a.end(),[&](auto& y){return abs(y)>cap;}))return false;
    reverse(a.begin(),a.end());
    return true;
}
string collapse(const Basis& F,int n,int p){
    static const vector<U> primes=moduli();
    Action action(F,n);
    Z M=1;
    vector<Z> f,a;
    int attempt=2;
    for(int z=0;z<int(primes.size())-1;z++){
        U q=primes[z];
        Row h=action.polynomial(q);
        if(h.size()<f.size()||h.empty())continue;
        if(h.size()>f.size()){f.assign(h.size(),0);M=1;}
        U b=inv(reduce(M,q),q);
        for(size_t j=0;j<h.size();j++){
            U k=(V64(h[j]+q-reduce(f[j],q))*b)%q;
            f[j]+=M*k;
        }
        M*=q;
        if(z+1<attempt)continue;
        attempt+=max(1,attempt/5);
        if(!recover(f,M,a))continue;
        U t=primes[z+1];Row y=action.polynomial(t);
        if(y.size()!=f.size()||!reduce(a.back(),t))continue;
        bool ok=true;
        for(size_t j=0;j<y.size();j++)if(reduce(a[j],t)!=V64(reduce(a.back(),t))*y[j]%t)ok=false;
        if(!ok)continue;
        check(res(a.back(),p)!=0,"leading");
        for(int x=0;x<p;x++){
            int v=0;
            for(auto c=a.rbegin();c!=a.rend();c++)v=(v*x+res(*c,p))%p;
            check(v!=0,"root");
        }
        ostringstream out;out<<a.size()-1;
        for(auto& c:a)out<<" "<<c;
        return out.str();
    }
    throw runtime_error("reconstruction limit");
}

string replay(const string& line) {
    istringstream in(line);
    string label,kind;
    int n,p,r,neq;
    check(bool(in>>label>>n>>neq>>kind>>p>>r),"header");
    check(neq>=4 && neq<=7 && n>=1&&n<=7 && r>0&&r<600 && p>=2&&p<=251,"header range");
    for(int i=2;i*i<=p;i++)check(p%i!=0,"composite modulus");
    vector<int> perm(n);
    for(int& i:perm)check(bool(in>>i),"permutation");
    auto sorted=perm;sort(sorted.begin(),sorted.end());
    for(int j=0;j<n;j++)check(sorted[j]==j,"bad permutation");
    vector<Poly> given(neq);
    for(auto& f:given)for(int i=0;i<=n;i++)for(int j=i;j<=n;j++){
        Z a;check(bool(in>>a),"input coefficient");
        if(a==0)continue;
        Mon m;if(i<n)m.bump(perm[i],1);if(j<n)m.bump(perm[j],1);
        f.emplace(m,a);
    }
    Basis F;
    for(int s=0;s<r;++s){
        int i,j;check(bool(in>>i>>j),"relation index");
        Poly h;
        if(i<0){
            check((i==-1||i==-2)&&j>=0 && j<neq,"input index");
            h=given[j];normalize(h);
        }else{
            check(i<s&&j>=0&&j<s,"relation dependencies");
            h=pair_relation(F[i],F[j]);
        }
        if(i!=-2)reduce_poly(h,F);
        check(!h.empty(),"empty relation");
        F.emplace_back(move(h));
    }

    if(kind=="pos")positive_test(F,n,in);
    else if(kind=="uni")univariate(F.back(),p);
    else {check(kind=="mat","certificate type");label+=" "+collapse(F,n,p);}
    string rest;check(!(in>>rest),"trailing input");
    return label;
}
int main(){
    ios::sync_with_stdio(false);
    string s;
    vector<string> input;
    while(getline(cin,s))input.push_back(s);
    int failures=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:failures)
    for(int i=0;i<int(input.size());i++){
        try{
            string id=replay(input[i]);
            #pragma omp critical
            cout<<id<<'\n';
        }catch(const exception& e){
            #pragma omp critical
            cerr<<"ERROR "<<input[i].substr(0,20)<<" "<<e.what()<<endl;
            failures++;
        }
    }
    return failures?1:0;
}
