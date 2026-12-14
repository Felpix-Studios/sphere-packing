#pragma once
#include "Unions.hpp"
namespace exact {
// The signature has lexicographic edge order in every dimension.
inline Poly minor(int n,int skip=-1){
    array<array<Poly,4>,4> h;
    int k=0;
    for(int i=0;i<n;++i){
        h[i][i]=1;
        for(int j=i+1;j<n;++j)h[j][i]=h[i][j]=X.at(k++);
    }
    vector<int> keep;
    for(int i=0;i<n;++i)if(skip!=i)keep.push_back(i);
    auto p=keep;
    Poly det=0;
    do{
        Poly v=1;
        for(size_t i=0;i<p.size();++i){
            v*=h[keep[i]][p[i]];
            for(size_t j=0;j<i;++j)if(p[j]>p[i])v=-v;
        }
        det+=v;
    }while(std::next_permutation(p.begin(),p.end()));
    return det;
}
inline Poly elementary(const Polys& a,int n){
    need(0<=n&&n<=int(a.size()),"elementary index");
    Polys p(n+1);p[0]=1;
    for(auto& w:a)for(int j=n;j>0;--j)p[j]+=w*p[j-1];
    return p.at(n);
}
inline Poly weight(const Block& b){
    int k=b.k,g=b.g;
    if(g==1)return 1;
    if((k==3&&g==5)||(k==4&&g==2))return minor(k);
    Polys a;
    if(k==4&&g>=9){
        for(int i=0;i<4;++i)a.push_back(minor(k,i));
        return elementary(a,g-8);
    }
    for(int i=0;i<k*(k-1)/2;++i)a.push_back((X[i]+1)*(rat(1,2)-X[i]));
    return elementary(a,k==4?g-2:g-1);
}
using Tiny=vector<pair<unsigned,long>>;
inline Tiny tiny(const Sparse& data,const Z& den){
    Tiny v;for(const auto& [k,c]:data)v.emplace_back(k,narrow(lift(c,den)));return v;
}
inline void checkWeight(const Tiny& v,const Poly& w){
    IntTerms data;
    for(const auto& [k,y]:v)need(data.emplace(k,y).second,"weight duplicate");
    Poly p=Poly::from(data);
    need(p.size()==w.size()&&w.size()>0,"weight support");
    Q scalar=p.content()/w.content();
    need(scalar>0&&p==w.mul(scalar),"invalid weight");
}
inline void product(IntTerms& dst,const IntTerms& a,const Tiny& b,int parity,const Z& factor){
    for(const auto& [key,x]:a)if(x!=0){
        Z c=x*factor;
        for(auto& [m,y]:b)if(parity<0||int((key+m)&1)==parity)accum(dst[key+m],c,y);
    }
}
inline void form(const Matrix& h,const vector<Tiny>& v,IntTerms& dst,int parity,long mult){
    int n=h.size();need(int(v.size())==n,"Gram length");
    IntTerms tmp;
    for(int i=0;i<n;++i){
        tmp.clear();
        for(int j=0;j<=i;++j)if(h[i][j]!=0){
            const Z q=h[i][j]*(i==j?1:2);
            for(const auto& [e,y]:v[j])accum(tmp[e],q,y);
        }
        for(auto& [w,y]:v[i]){
            long x=narrow(Z(y)*mult);
            for(const auto& [m,c]:tmp)
                if(c!=0&&(parity<0||int((w+m)&1)==parity))accum(dst[w+m],c,x);
        }
    }
}
inline void sos(const fs::path& dir,const Scales& s,Residual& R){
    array<int,5> used{};
    for(auto& b:s.blocks)if(b.k&&(b.k==4||!R.parity)){
        int k=b.k,parity=k==4?R.parity:-1;
        auto p=basis(dir,b);
        auto h=matrix(b.dense(dir)),t=matrix(b.transform(dir));
        need(t.n==h.n&&t.m==p.n,"quadratic dimensions");
        const Poly w=weight(b);
        vector<vector<Tiny>> vecs(p.m);
        vector<Tiny> weights;
        for(int a=0;a<p.m;++a){
            weights.push_back(tiny(p.weight(a),s.w));checkWeight(weights.back(),w);
            for(int i=0;i<p.n;++i){
                auto v=tiny(p.at(a,i),s.v);
                for(auto [m,y]:v)need(2*sumdeg(unpack(m))+w.degree()<=16&&y!=0,"SOS product degree");
                vecs[a].emplace_back(std::move(v));
            }
        }
        for(int part=0;part<=1;++part){
            Z den=part?s.large:s.small;
            if(std::none_of(h.entries.begin(),h.entries.end(),[&](const Q& q){return int(bits(q.get_den())>1024)==part;}))continue;
            auto A=congruence(t,h,s.t,den,part);
            Z factor=s.f*quotient(s.x,den);
            // A constant weight can be accumulated directly, with the final parity.
            // For other weights we keep just one unweighted vector square at a time.
            for(int a=0;a<p.m;++a){
                IntTerms tmp;
                if(w.degree()==0){
                    need(weights[a].size()==1&&weights[a][0].first==0,"constant weight");
                    auto& total=R.coeff[k];
                    if(part==1){
                        if(a==0)for(auto& row:A)for(Z& x:row)x*=factor;
                        form(A,vecs[a],total,parity,weights[a][0].second);
                    }else{
                        form(A,vecs[a],tmp,parity,weights[a][0].second);
                        for(auto& [key,x]:tmp)mpz_addmul(total[key].get_mpz_t(),factor.get_mpz_t(),x.get_mpz_t());
                    }
                }else{
                    form(A,vecs[a],tmp,-1,1);
                    product(R.coeff[k],tmp,weights[a],parity,factor);
                }
            }
        }
        ++used[k];trace("SOS",b.name,p.m,p.n,R.coeff[k].size());
    }
    if(!R.parity){
        need(used[2]==2&&used[3]==15,"SOS23 count");
        R.finish(2);R.finish(3);
    }
    need(used[4]==50,"SOS4 count");R.finish(4);
}
inline void kissingZeros(const fs::path& dir,const Scales& scales,const Residual& result){
    const Block block{2,2,1,"sos2_2"};
    auto tr=matrix(block.transform(dir));auto v=basis(dir,block);
    need(tr.n==6&&tr.m==8&&v.m==1&&v.n==8,"kissing factor shape");
    Poly q;
    for(int i=0;i<8;++i){
        Q y=tr.at(i,0)+tr.at(i,1)+tr.at(i,2);
        for(const auto& term:v.at(0,i)){
            auto e=unpack(term.key);q+=X[0].power(int(e[0]))*Q(term.q*y);
        }
    }
    need(q==X[0]*(2*X[0]+1),"interior pair roots");
    const auto& price=result.coeff.at(2);
    for(Q u:{Q(-1),rat(-1,2),Q(0),rat(1,2)}){
        Z test=0;
        for(auto& [e,y]:price){
            Z m=lift(rationalPower(u,int(unpack(e)[0])),Z(1)<<16);
            test+=m*y;
        }
        need(test==0,"missing pair zero");
    }
    need(scales.blocks.size()==127&&weight(block)==(1+X[0])*(rat(1,2)-X[0]),"pair weight");
    trace("PASS pair roots -1 -1/2 0 1/2");
}
inline void verify(const fs::path& dir,const fs::path& zonal,const fs::path& exports){
    controls();selfTest();Scales s(dir);
    auto frames=buildFrames();matchFrames(frames,zonal);
    for(int parity:{0,1}){
        Residual R(parity);
        angular(dir,exports,s,frames,R);
        if(!parity)kissingZeros(dir,s,R);
        sos(dir,s,R);
    }
    // The sparse identities prove every coefficient, including coefficients absent on both sides.
    cout<<"PASS_EXACT_UNIONS k=0..4 ordered=1,3,9,12,6 PD=127 frames=490 SOS=2,15,50 degree=16 quartet=74613\n";
}
}
