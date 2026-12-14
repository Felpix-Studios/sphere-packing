#pragma once
#include "Quartet.hpp"
namespace d4 {
inline Q norm1(const Poly& onUnit,int degree=16){
    onUnit.check(degree,1);
    Q s=onUnit.content();auto table=toCheb(X[0],0,1,degree);Poly q;
    onUnit.integers([&](const Exp& e,const Z& v){q+=table[e[0]].mul(v);});
    return L1(q)*abs(s);
}
inline vector<Q> coefficients(const Poly& p,const Q& left,const Q& right,int degree){
    p.check(degree,1);need(left<right&&degree<=24,"Bernstein arguments");
    auto a=p.sub({left+(right-left)*X[0]});vector<Q> b(degree+1);
    a.terms([&](const Exp& e,const Q& x){
        int j=int(e[0]);for(int i=j;i<=degree;++i)b[i]+=x*rat(binom(i,j),binom(degree,j));
    });
    return b;
}
inline pair<vector<Q>,vector<Q>> divide1(vector<Q> b){
    int n=int(b.size());vector<Q> l(n),r(n);
    for(int i=0;i<n;++i){
        l[i]=b[0];r[n-1-i]=b[n-1-i];
        for(int j=0;j<n-1-i;++j)b[j]=(b[j]+b[j+1])/2;
    }
    return {l,r};
}
inline Q floor1(const Poly& p,const Q& left,const Q& right,int degree,int levels,bool exhaustive=false){
    vector<Q> start=coefficients(p,left,right,degree);
    Q best=std::min(start.front(),start.back());
    std::function<Q(const vector<Q>&,int)> walk=[&](const vector<Q>& a,int depth)->Q{
        Q v=*std::min_element(a.begin(),a.end());
        best=std::min(best,std::min(a.front(),a.back()));
        if(depth==0||(!exhaustive&&v>best-rat(1,10000000)))return v;
        auto [l,r]=divide1(a);Q x=walk(l,depth-1),y=walk(r,depth-1);
        return std::min(x,y);
    };
    return walk(start,levels);
}
constexpr int size3=4913;
using Cube=vector<Z>;
using Ind=array<int,3>;
using Bounds=array<Q,3>;
inline pair<Cube,Cube> split3(const Cube& v,int axis){
    need(int(v.size())==size3&&axis>=0&&axis<3,"cube split");
    int stride=axis==0?1:(axis==1?17:289);
    Cube l(size3),r(size3);array<Z,17> b;
    for(int k=0;k<size3;k+=17*stride)for(int z=0;z<stride;++z){
        const int off=k+z;
        for(int i=0;i<=16;++i)b[i]=v[off+i*stride];
        for(int i=0;i<=16;++i){
            l[off+i*stride]=b[0]<<(16-i);
            r[off+(16-i)*stride]=b[16-i]<<(16-i);
            for(int j=0;j<16-i;++j)b[j]+=b[j+1];
        }
    }
    return {std::move(l),std::move(r)};
}
// An exclusion by spherical triangle inequalities, independent of the
// midpoint determinant test. Angles decrease with each cosine.
inline bool angleOutside(const Bounds& lo,const Bounds& hi){
    auto below=[](const Q& x,const Q& u,const Q& v){
        Q d=u*v-x;return d>0&&d*d>(1-u*u)*(1-v*v);
    };
    for(int i=0;i<3;++i){
        int j=(i+1)%3,k=(i+2)%3;
        // min i > max j + max k, with the latter below pi.
        if(lo[j]+lo[k]>0&&below(hi[i],lo[j],lo[k]))return true;
        // sum of minima exceeds 2*pi, with min j + min k above pi.
        if(hi[j]+hi[k]<0&&below(hi[i],hi[j],hi[k]))return true;
    }
    return false;
}
inline Q box3(const Poly& p,const Q& c,const Q& b,const Q& target,const string& label){
    p.check(16,3);
    need(c>0&&b>0&&c<1&&b<1&&target>0,"triple domain");
    const Bounds caps={c,b,b};
    // P expressed in ordinary powers of three variables in [0,1].
    auto unit=p.sub({(1+c)*X[0]-1,(1+b)*X[1]-1,(1+b)*X[2]-1});
    // Encode degree-16 Bernstein coefficients as powers in three dummy variables.
    Basis B;
    for(int i=0;i<3;++i){
        auto u=powers(X[i],16);
        for(int j=0;j<=16;++j){
            Poly q;for(int k=j;k<=16;++k)q+=u[k]*binom(k,j);
            B[i].push_back(q/binom(16,j));
        }
    }
    Poly coeff=changeAxes(unit,B,3);
    Cube v(size3);
    coeff.integers([&](const Exp& e,const Z& z){v.at(e[0]+17*e[1]+289*e[2])=z;});
    const Q scale=abs(coeff.content());
    Q maxBound=0;int nodes=0,skips=0,leaves=0,splits=0,maxDepth=0;
    std::function<void(const Cube&,const Bounds&,const Bounds&,int)> visit;
    visit=[&](const Cube& a,const Bounds& lo,const Bounds& hi,int depth){
        need(depth<=14&&++nodes<120000,"triple subdivision cap");
        maxDepth=std::max(maxDepth,depth);
        if(angleOutside(lo,hi)){++skips;return;}
        const Z* largest=&a[0];
        for(const auto& z:a)if(mpz_cmpabs(z.get_mpz_t(),largest->get_mpz_t())>0)largest=&z;
        Q cost=scale*abs(*largest)/(Z(1)<<(48*depth));
        if(cost<=target){++leaves;maxBound=std::max(cost,maxBound);return;}
        ++splits;
        Bounds mid;for(int i=0;i<3;++i)mid[i]=(lo[i]+hi[i])/2;
        // Test the whole cube, including all six possible orderings.
        auto ab=split3(a,0);
        for(int i=0;i<2;++i){
            auto xy=split3(i?ab.second:ab.first,1);
            for(int j=0;j<2;++j){
                auto pq=split3(j?xy.second:xy.first,2);
                for(int k=0;k<2;++k){
                    Ind w={i,j,k};Bounds l,r;
                    for(int t=0;t<3;++t){l[t]=w[t]?mid[t]:lo[t];r[t]=w[t]?hi[t]:mid[t];}
                    visit(k?pq.second:pq.first,l,r,depth+1);
                }
            }
        }
    };
    visit(v,{-1,-1,-1},caps,0);
    need(nodes==8*splits+1&&nodes==leaves+skips+splits&&leaves>0,"triple cover");
    trace("TRIPLE",label,"nodes",nodes,"outside",skips,"positive-domain bounds",leaves,"depth",maxDepth,"error",maxBound.get_d());
    return maxBound;
}
inline void boundControls(){
    auto& x=X[0];
    need(norm1(3*x*x)==3&&norm1(2*x*x-1)==1,"norm convention");
    need(floor1(1+x+x*x,-1,1,16,2,true)==rat(3,4),"minimum");
    need(!angleOutside({-1,-1,-1},{0,0,0})&&!angleOutside({-1,-1,1},{-1,-1,1}),"feasible face");
    need(!angleOutside({-1,0,0},{-1,0,0})&&!angleOutside({1,1,1},{1,1,1}),"singular boundaries");
    need(angleOutside({-1,-1,-1},{-1,-1,-1})&&angleOutside({-1,1,1},{-1,1,1}),"infeasible corners");
    auto h=rat(1,2);
    need(!angleOutside({-h,-h,-h},{-h,-h,-h})&&angleOutside({-1,-1,-1},{-h,-h,-h-rat(1,1000000)}),"angular equality");
    need(box3(x*X[1]*X[2],h,h,1,"control")==1,"tensor product control");
    trace("PASS angular and Bernstein controls");
}
} // namespace d4
