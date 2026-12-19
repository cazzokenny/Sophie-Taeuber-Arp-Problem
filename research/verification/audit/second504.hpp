// Additional arithmetic checks for the side-504 run. No floating point.
// All products use at most nine terms and original absolute coefficient
// limits. Compile this second reader with checked signed arithmetic.
struct Shadow {
    W sums[D+1]{};
    const L* terms[12]{};
    W weight[12]{};
    int used=0;
    void record(const L& a,W m) {
        assert(m>=0 && used<12);
        terms[used]=&a;
        weight[used++]=m;
        for(int j=D;j>=0;--j)sums[j]+=m*W(a[j]);
    }
    // Maximize by selecting a corner in the unpinned coordinates. Then
    // evaluate the uncombined inequalities at this same corner and sum.
    W corner(int pinned=-1) const {
        W ans=0;
        for(int i=0;i<used;i++) {
            const L& t=*terms[i];
            W v=t[D];
            for(int j=0;j<D;++j)if(j!=pinned)v+=sums[j]<0?-W(t[j]):W(t[j]);
            ans+=weight[i]*v;
        }
        return ans;
    }
    void check(int i,int sign,int end) const {
        assert(0<=end && end<=(int)grid.size());
        const W m=sums[i];
        if(m*sign<=0) {
            assert(end==(sign==1?0:int(grid.size())));
            return;
        }
        const W c=corner(i);
        auto keeps=[&](int j) {
            auto t=grid.at(j);
            return W(t.first)*m+W(t.second)*c>=0;
        };
        // Monotonicity plus the points on each side determines the
        // endpoint uniquely, including equality and empty intervals.
        if(end>0)assert(keeps(end-1)==(sign<0));
        if(end<(int)grid.size())assert(keeps(end)==(sign>0));
    }
};
inline void twice(const I* h,const L* bounds,I U,I threshold,int w,const L& out) {
    W t=0;
    for(int j=0;j<6;j++) {
        assert(h[(j+1)%6]+h[(j+5)%6]>=h[j]);
        t+=W(h[j])*(2*h[(j+1)%6]-h[j]);
    }
    assert(t>0);
    W z=2*w*t*U*U;
    assert(threshold>=0 && W(3)*threshold*threshold<=z &&
           z<W(3)*(threshold+1)*(threshold+1));
    for(int i=0;i<=D;i++) {
        W q=0;
        for(int j=0;j<6;j++)
            q+=W(h[j])*(bounds[(j+5)%6][i]+bounds[(j+1)%6][i]-bounds[j][i]);
        assert(q*U-(i==D?threshold:0)==out[i]);
    }
}
inline void verifyGrid() {
    set<Pt> expected;
    for(int b=1;b<=504;++b) {
        int step=(b%3?3:1);
        if(step*b>504)continue;
        for(int a=1-b;a<b;++a)if(gcd(abs(a),b)==1)expected.insert({a,b});
    }
    assert(grid.size()==51659 && grid.size()==expected.size());
    for(int i=0;i<(int)grid.size();++i) {
        auto [n,d]=grid[i];
        assert(expected.erase({n,d})==1);
        if(i)assert(n*grid[i-1].second>d*grid[i-1].first);
    }
    assert(expected.empty());
}
