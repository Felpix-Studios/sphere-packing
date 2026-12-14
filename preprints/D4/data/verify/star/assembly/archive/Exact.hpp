#pragma once
#include "Parse.hpp"
namespace exact {
// One global integer scale, with a short subscale to speed up the many short entries.
struct Scales {
    Z small=1,large=1,x=1,t=1,v=1,w=1;
    const Z f=2029052025;
    Z denominator() const{return x*t*t*v*v*w*f;}
    const vector<Block> blocks;
    Scales(const fs::path& dir):blocks(inventory(dir)){
        int n=0,entries=0,largeCount=0;
        for(const auto& b:blocks){
            auto h=matrix(b.dense(dir)),a=matrix(b.transform(dir));
            h.positive();n+=h.n;
            need(h.n==a.n,"transform width");
            for(auto& q:h.entries){
                auto& d=q.get_den();bool big=bits(d)>1024;
                extend(big?large:small,d);++entries;largeCount+=big;
            }
            for(auto& q:a.entries)extend(t,q.get_den());
            if(!b.k)continue;
            auto p=basis(dir,b);need(p.n==a.m,"SOS length");
            for(int j=0;j<int(p.rows.size());++j)
                for(auto& y:p.rows[j])extend(j<p.m?w:v,y.q.get_den());
        }
        x=large;extend(x,small);
        need(n==3726&&entries==456222&&largeCount==5870,"matrix sizes");
        need(bits(small)==220&&bits(large)==52322&&bits(t)==67&&v==144&&w==147456,"scale inventory");
        trace("PASS_PD",blocks.size(),"pivots",n,"large",largeCount,"integer scale bits",bits(denominator()));
    }
};
inline Z lift(const Q& q,const Z& scale){
    return q.get_num()*quotient(scale,q.get_den());
}
using Row=vector<pair<int,Z>>;
using Matrix=vector<vector<Z>>;
inline Matrix congruence(const RMatrix& A,const RMatrix& B,const Z& t,const Z& den,int part){
    // part=-1 for every entry, 0 for short fractions and 1 for long fractions
    B.symmetric();need(A.n==B.n&&-1<=part&&part<=1,"congruence");
    vector<Row> a(A.m);
    for(int i=0;i<A.m;++i)for(int k=0;k<A.n;++k)if(A.at(i,k)!=0)
        a[i].emplace_back(k,lift(A.at(i,k),t));
    Matrix b(B.n,vector<Z>(B.n));
    for(int i=0;i<B.n;++i)for(int j=0;j<=i;++j){
        auto& q=B.at(i,j);
        if(part==-1||(bits(q.get_den())>1024)==part)b[j][i]=b[i][j]=lift(q,den);
    }
    Matrix h(A.m);
    vector<Z> v(B.n);
    for(int i=0;i<A.m;++i){
        h[i].resize(i+1);std::fill(v.begin(),v.end(),0);
        for(auto& [k,y]:a[i])for(int j=0;j<B.n;++j)if(b[k][j]!=0)
            mpz_addmul(v[j].get_mpz_t(),b[k][j].get_mpz_t(),y.get_mpz_t());
        for(int s=0;s<=i;++s)for(auto& [j,z]:a[s])if(v[j]!=0)
            mpz_addmul(h[i][s].get_mpz_t(),v[j].get_mpz_t(),z.get_mpz_t());
    }
    return h;
}
inline const Z& get(const Matrix& h,int i,int j){
    return h.at(std::max(i,j)).at(std::min(i,j));
}
inline void accum(Z& dst,const Z& a,long y){
    if(y>=0)mpz_addmul_ui(dst.get_mpz_t(),a.get_mpz_t(),ulong(y));
    else mpz_submul_ui(dst.get_mpz_t(),a.get_mpz_t(),0UL-ulong(y));
}
inline long narrow(const Z& a){
    need(a.fits_slong_p(),"coefficient too wide");return a.get_si();
}
inline void selfTest(){
    std::istringstream a("3 2\n1 0\n1 -2\n-1 1//2\n"), b("2 2\n2 -1//3\n-1//3 2\n");
    auto h=congruence(RMatrix(a),RMatrix(b),2,3,-1);
    need(get(h,0,1)==32&&get(h,1,2)==-58&&get(h,1,1)==136&&get(h,2,2)==34,"congruence control");
}
using Accum=array<IntTerms,5>;
struct Residual{
    int parity;
    Accum coeff;
    explicit Residual(int p):parity(p){need(p==0||p==1,"parity");}
    bool accepts(int k,unsigned e)const{return k==4?int(e&1)==parity:parity==0;}
    void zero(int k)const {
        for(auto& [e,c]:coeff.at(k)){
            need(accepts(k,e)&&sumdeg(unpack(e))<=16,"output exponent");
            need(c==0,"nonzero coefficient order "+to_string(k)+" key "+to_string(e)+" bits "+to_string(bits(c)));
        }
    }
    void finish(int k){
        zero(k);auto& p=coeff[k];int dim=k*(k-1)/2;
        int checked=0,nonempty=0;
        Exp e{};
        std::function<void(int,int)> visit=[&](int j,int left){
            if(j==dim){
                auto key=pack(e);if(!accepts(k,key))return;
                auto pos=p.find(key);++checked;
                if(pos!=p.end()){need(pos->second==0,"nonzero residual");++nonempty;}
                return;
            }
            for(int a=0;a<=left;++a){e[j]=a;visit(j+1,left-a);}
        };
        visit(0,16);
        need(nonempty==int(p.size()),"stray monomial");
        const int expected=k==4?(parity?31548:43065):int(binom(16+dim,dim));
        need(checked==expected,"monomial total");
        need(!p.empty(),"empty output register");
        auto& y=p.begin()->second;
        ++y;reject([&](){zero(k);},"changed output coefficient");--y;
        trace("PASS_IDENTITY order",k,"parity",parity,"coefficients",checked,"sparse support",p.size());
    }
};
}
