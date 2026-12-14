#pragma once
#include "Frames.hpp"
namespace d4 {
using Basis=array<Polys,6>;
// Applying a univariate basis one coordinate at a time avoids exponentially
// many products when all 74,613 coefficients are present.
inline Poly changeAxes(const Poly& input,const Basis& maps,int n=6){
    Poly v=input;
    for(int i=0;i<n;++i){
        const auto& m=maps[i];Q scale=v.content();vector<IntTerms> a(m.size());
        v.integers([&](Exp e,const Z& c){auto degree=e[i];e[i]=0;a.at(degree).emplace(pack(e),c);});
        v=0;
        for(size_t j=0;j<m.size();++j)if(!a[j].empty())v+=Poly::from(a[j])*m[j];
        v=v.mul(scale);
    }
    return v;
}
inline Poly substituteCross(const Poly& raw){
    // Keep u and v. Group by all four cross exponents before substituting.
    auto& [u,v,a,b,c,d]=X;
    const array<Poly,4> S={a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d};
    map<unsigned,IntTerms> rows;
    raw.integers([&](const Exp& e,const Z& h){
        unsigned f=pack(e);rows[f>>10].emplace(f&1023U,h);
    });
    // Inner Horner expansion, each term times at most one linear polynomial.
    std::function<Poly(int,map<unsigned,IntTerms>&)> go;
    go=[&](int k,map<unsigned,IntTerms>& parts)->Poly{
        if(k==4){need(parts.size()==1&&parts.count(0),"extra cross exponent");return Poly::from(parts.at(0));}
        vector<map<unsigned,IntTerms>> down(15);
        for(auto& [e,m]:parts)down.at(e&31U).emplace(e>>5,std::move(m));
        int d=14;while(d>=0&&down[d].empty())--d;
        Poly r;
        for(;d>=0;--d){
            if(r.size())r*=S[k];
            if(!down[d].empty())r+=go(k+1,down[d]);
        }
        return r;
    };
    Poly t=go(0,rows).mul(raw.content());
    t.check(16,6);
    need(t==t.relabel({1,0,2,4,3,5})&&t==t.relabel({0,1,4,5,2,3})&&
         t==t.relabel({0,1,3,2,5,4}),"pair reversals and exchange");
    return t;
}
inline Poly frameFeature(const Poly& p,const Key& key){
    // Homogenize before substituting the four linear forms.
    auto [l,m,i,j]=key;
    Poly out;
    auto& u=X[0];auto& v=X[1];
    auto U=powers(2+2*u,7),Um=powers(2-2*u,7),V=powers(2+2*v,7),Vm=powers(2-2*v,7);
    p.integers([&](const Exp& a,const Z& c){
        const int s=int(a[0]),t=int(a[1]),r=int(a[2]),b=int(a[3]);
        Poly z=U.at((l-i-s-r)/2)*Um.at((m+i-t-b)/2)*V.at((l-j-s-t)/2)*Vm.at((m+j-r-b)/2);
        z.integers([&](Exp e,const Z& w){
            std::copy_n(a.begin(),4,e.begin()+2);out.push(e,w*c*z.content().get_num());
        });
        need(z.content().get_den()==1,"integral norms");
    });
    out.finish(p.content());
    return out;
}
struct Angular {
    Poly k2,k3,k4,extraMix,extraQQ,face,faces;
    array<Poly,3> pivot;
    Q faceNorm=0,extraDiag=0;
    Angular(const FrameTable& frames,const Files& f,const Grams& g){
        // Construct all (i,j), without folding transpose pairs.
        Poly sum;int blocks=0,uses=0;
        for(int l=0;l<=14;++l)for(int m=0;m<=l&&m+l<=14;++m){
            int count=0;for(int i=m%2;i<=l-m;i+=2)++count;
            if(!count)continue;
            const int degree=(16-l-m)/2,n=count*(degree+1);
            string name="Z"+to_string(l)+"_"+to_string(m);
            const auto& h=g.pairG.get(name,n);++blocks;
            for(int i=m%2;i<=l-m;i+=2)for(int j=m%2;j<=l-m;j+=2){
                Key key={l,m,i,j};++uses;
                Poly psi=frameFeature(frames.at(key),key);
                Poly hpoly;
                for(int a=0;a<=degree;++a)for(int b=0;b<=degree;++b)
                    hpoly.push({ulong(a),ulong(b)},h.at(a*count+i/2,b*count+j/2));
                hpoly.finish(1);sum+=psi*hpoly;
                if(f.j!=1||m!=0||l==0||j!=0)continue;
                // The additional column is evaluated at the repeated direction (e,e).
                auto& t=X[0];auto& x=X[1];auto& y=X[2];
                const auto& b=g.ext.get(name,n+1);
                Z v=Z(l+1)<<(384-3*l),c;mpz_sqrt(c.get_mpz_t(),v.get_mpz_t());
                need(c*c<=v&&(c+1)*(c+1)>v,"floor square root");
                Q scale=rat(c,unit192);
                Poly mix=psi.sub({t,1,2*(x+y),2*(x-y),0,0});
                need(mix==mix.tri(0,2,1),"singleton swap");
                Poly price;
                for(int a=0;a<=degree;++a)price+=t.power(a)*b(n,a*count+i/2);
                extraMix+=2*mix*price*scale;
                if(i==0){
                    Poly q=mix.sub({1,t,t});q.check(l,1);
                    need(q==recursion(t,l,'U')[l]*rat(1L<<(3*l),(l+1)*(l+1)),"repeated normalization");
                    extraQQ+=scale*scale*b(n,n)*q;
                }
            }
        }
        need(blocks==60&&uses==int(frames.size()),"kernel inventory");g.pairG.done();g.ext.done();
        extraDiag=extraQQ.value({1});need(f.j==1?extraDiag>0:extraDiag==0,"singleton diagonal");
        auto T=substituteCross(sum/unit192);
        trace("KERNEL",f.j,"ordered frame products",uses,"terms",T.size());
        auto& t=X[0];auto& x=X[1];auto& y=X[2];
        k2=T.sub({t,t,1,t,t,1});
        auto share=2*T.sub({t,x,1,x,t,y});
        pivot={share,share.tri(0,2,1),share.tri(1,2,0)};
        k3=pivot[0]+pivot[1]+pivot[2];
        // Each choice of first pair fixes its complementary second pair.
        for(int a=0;a<4;++a)for(int b=a+1;b<4;++b){
            vector<int> other;
            for(int i=0;i<4;++i)if(i!=a&&i!=b)other.push_back(i);
            int c=other[0],d=other[1];
            k4+=T.relabel({edge(a,b),edge(c,d),edge(a,c),edge(a,d),edge(b,c),edge(b,d)});
        }
        k2.check(16,1);k3.check(16,3);k4.check(16,6);
        need(k3==sym3(k3)&&k2.size()==17&&k3.size()==966,"overlap symmetry and dimensions");
        // Directly average the three-angle price in all six orders.
        auto v=items(f.face["h"],147);int at=0;
        array<Polys,3> B;
        for(int i=0;i<3;++i)B[i]=recursion(mapToUnit(X[i],-1,f.cap),14,'T');
        for(int a=0;3*a<=14;++a)for(int b=a;a+2*b<=14;++b)for(int c=b;a+b+c<=14;++c){
            Q q=rat(znum(v.at(at++),300),unit192);faceNorm+=abs(q);
            face+=q*B[0][a]*B[1][b]*B[2][c];
        }
        face=sym3(face);face.check(14,3);need(at==147,"face count");
        for(int skip=0;skip<4;++skip){
            vector<int> u;
            for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)if(i!=skip&&j!=skip)u.push_back(edge(i,j));
            need(u.size()==3,"face incidence");faces+=face.tri(u[0],u[1],u[2]);
        }
        trace("INCIDENCE",f.j,k2.size(),k3.size(),k4.size(),"face",face.size(),"4 copies, l1",faceNorm.get_d());
    }
};
} // namespace d4
