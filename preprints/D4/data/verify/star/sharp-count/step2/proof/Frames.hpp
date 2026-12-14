#pragma once
#include "Poly.hpp"
namespace d4 {
// Recover all frame inner products without ps.cpp. See Frames.md.
using Key=array<int,4>; // l,m,i,j
using FrameTable=map<Key,Poly>;
using Dims=array<int,3>; // multiplicities of determinant, first column and second
using Hom=map<Dims,Poly>;
inline long factorial(int n){
    need(n>=0&&n<=16,"factorial range");long x=1;while(n>0)x*=n--;return x;
}
inline Hom convolve(const Hom& a,const Hom& b){
    Hom w;
    for(const auto& [u,p]:a)for(const auto& [v,q]:b){
        Dims e={u[0]+v[0],u[1]+v[1],u[2]+v[2]};
        if(2*e[0]+e[1]+e[2]<=14)w[e]+=p*q;
    }
    return w;
}
inline Hom constantTerms(){
    // Coordinates are a, i*b, c, i*d, i*e*g and the marker z.
    auto& [a,b,c,d,j,z]=X;
    const Poly A=a-b,B=a+b,F=c-d,G=c+d;
    const Poly u=1-A*B,v=1-F*G,r=-a*c+b*d;
    const array<Poly,3> mid={2*(a*d-b*c-j),A+z*B,F+z*G};
    const array<Poly,3> p0={F,-z,0},p1={-A,0,-z},q0={G,1,0},q1={-B,0,1};
    Hom m,p;
    for(int i=0;i<3;++i){
        Dims x{};++x[i];m[x]=mid[i];
        for(int k=0;k<3;++k){
            Dims y=x;++y[k];
            p[y]+=p0[i]*(u*q0[k]+(r-j)*q1[k])+p1[i]*((r+j)*q0[k]+v*q1[k]);
        }
    }
    // [t^0](M+t L + t^{-1} U)^l with the three choices marked.
    Hom result,paired;paired[Dims{}]=1;
    for(int k=0;k<=7;++k){
        Hom h=paired;
        for(int l=2*k;l<=14;++l){
            long ways=binom(l,k)*binom(l-k,k);
            for(const auto& [e,g]:h)if((e[0]+e[2])%2==0)result[e]+=g*ways;
            if(l<14)h=convolve(h,m);
        }
        if(k<7)paired=convolve(paired,p);
    }
    return result;
}
inline vector<Poly> reduceFrame(const Poly& p,int s){
    // The reflection removes odd powers of e*g. Restore b,d to the real frame.
    // The surviving square of i*e*g is (a*c+b*d)^2-(1-a^2-b^2)(1-c^2-d^2).
    auto& [a,b,c,d,j,z]=X;
    const Poly R=(a*c+b*d).power(2)-(1-a*a-b*b)*(1-c*c-d*d);
    array<Polys,8> pieces;for(auto& v:pieces)v.resize(s+1);
    p.integers([&](Exp e,Z coef){
        if(e[4]%2)return;
        need(e[4]<=14&&e[5]<=ulong(s),"frame marker degree");
        if(((e[1]+e[3])/2)%2)coef=-coef;
        auto& y=pieces[e[4]/2][e[5]];
        // Mark the imaginary coefficients until all z powers have been paired.
        e[4]=0;e[5]=(e[1]+e[3])%2;y.push(e,coef);
    });
    Polys q(s+1);Q scale=p.content();
    for(int k=7;k>=0;--k)for(int t=0;t<=s;++t){
        auto& y=pieces[k][t];y.finish(scale);q[t]=q[t]*R+y;
    }
    return q;
}
inline FrameTable buildFrames(){
    auto terms=constantTerms();FrameTable table;size_t projected=0;
    for(auto& [u,P]:terms){
        int m=u[0],s=u[1]+u[2],l=m+s,L=l+m,j=u[2];
        need(l<=14&&L<=14&&((j+m)%2==0),"projection indices");
        auto v=reduceFrame(P,s);
        Q normalize=rat(1,binom(l,m)*binom(s,j));
        for(int i=m%2;i<=s;i+=2){
            Poly a;
            for(int t=0;t<=s;++t){
                long sum=0;
                for(int r=0;r<=i;++r)sum+=(r%2?-1:1)*binom(i,r)*binom(s-i,t-r);
                long sign=((i-m)%4==0?1:-1);
                Q weight=rat(sign*(1L<<l)*sum,(s+1)*(L+1)*binom(s,t)*binom(L,l-t));
                a+=v[t].mul(weight);
            }
            a=a.mul(normalize);need(a.degree(5)<=0,"imaginary component after contraction");a.check(14,4);
            need(a.size()&&table.emplace(Key{l,m,i,j},std::move(a)).second,"frame polynomial");
            projected+=i>=j;
        }
    }
    int entries=0;Z den=1;
    for(const auto& [k,p]:table){
        auto [l,m,i,j]=k;
        need(table.at({l,m,j,i})==p.tri(0,2,1),"frame transpose");
        if(i>=j){
            entries+=p.size();Z d=p.content().get_den();mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),d.get_mpz_t());
        }
        p.terms([&](Exp a,const Q&){
            for(int x:{l-i-int(a[0]+a[2]),m+i-int(a[1]+a[3]),l-j-int(a[0]+a[1]),m+j-int(a[2]+a[3])})
                need(x>=0&&x%2==0,"homogeneous frame degrees");
        });
    }
    need(projected==490&&den==2029052025&&entries==22562,"frame certificate size");
    trace("FRAMES",projected,entries,"denominator",den);
    return table;
}
// For comparison only. This reader is never a source of coefficients for the angular kernels.
inline void matchFrames(const FrameTable& table,const fs::path& dir){
    int count=0;
    for(const auto& [k,p]:table){
        auto [l,m,i,j]=k;if(i<j)continue;
        string file="P_"+to_string(l)+"_"+to_string(m)+"_"+to_string(i)+"_"+to_string(j)+".txt";
        std::ifstream s(dir/file);need(bool(s),"frame path "+file);
        map<Exp,Q> coef;
        for(int a=0;a<p.size();++a){
            Exp e{};for(int d=0;d<4;++d)e[d]=integer(word(s,3),0,14);
            string w=word(s,56);auto r=w.find("//");if(r!=string::npos)w.erase(r,1);
            need(coef.emplace(e,rational(w)).second,"duplicate frame entry");
        }
        need(word(s)=="#"&&word(s)=="end"&&word(s)==to_string(p.size()),"frame trailer");end(s);
        p.terms([&](Exp e,const Q& q){need(coef.at(e)==q,"frame mismatch "+file);});++count;
    }
    need(count==490,"table count");trace("PASS_FRAME_COMPARISON",count);
}
} // namespace d4
