#pragma once
#include "Exact.hpp"
namespace exact {
struct Relabel {
    int order,a,b;
    array<int,6> indices;
    unsigned operator()(const Exp& input)const{
        // -1 is an identical endpoint or the empty-set dummy. Substitute 1 there.
        Exp e{};for(int i=0;i<6;++i)if(indices[i]>=0)e[indices[i]]+=input[i];
        return pack(e);
    }
};
inline vector<Relabel> unions(){
    vector<Relabel> out;
    for(int n=0;n<=4;++n){
        int size=1<<n,count=0,edges=0;
        int table[5][5];
        for(auto& row:table)std::fill_n(row,5,-1);
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)table[i][j]=table[j][i]=edges++;
        auto names=[&](int mask){
            int i=4,j=4;
            for(int k=0;k<n;++k)if(mask>>k&1){if(i==4)i=k;j=k;}
            return pair(i,j);
        };
        for(int a=0;a<size;++a)for(int b=0;b<size;++b)if((a|b)==size-1){
            int r=std::popcount(unsigned(a)),s=std::popcount(unsigned(b));
            if(r>2||s>2)continue;
            auto [i,j]=names(a);auto [k,l]=names(b);
            out.push_back({n,r,s,{table[i][j],table[k][l],table[i][k],table[i][l],table[j][k],table[j][l]}});
            ++count;
        }
        need(count==array{1,3,9,12,6}.at(n),"ordered unions");
    }
    return out;
}
using Group=array<int,5>; // sizes, first and second internal degrees, homogeneous cross degree
using Groups=map<Group,IntTerms>;
inline Groups rawFrames(const fs::path& dir,const Scales& s,const FrameTable& frames){
    const array<Polys,4> powers4={powers(2+2*X[0],7),powers(2-2*X[0],7),
                                  powers(2+2*X[1],7),powers(2-2*X[1],7)};
    map<Key,vector<pair<Exp,Z>>> norms;
    auto leg=[&](const Key& a)->const auto&{
        if(!norms.count(a)){
            Poly v=1;
            for(int i=0;i<4;++i){
                need(a[i]>=0&&a[i]%2==0,"leg exponent");
                v*=powers4[i].at(a[i]/2);
            }
            v.terms([&](const Exp& e,const Q& q){
                need(q.get_den()==1,"leg integrality");norms[a].emplace_back(e,q.get_num());
            });
        }
        return norms.at(a);
    };
    Groups raw;
    int signatures=0,entries=0;
    for(const auto& block:s.blocks)if(!block.k){
        int l=block.g,m=block.r;
        vector<array<int,3>> ids;
        if(l==0)ids.push_back({0,0,0});
        if(m==0)ids.push_back({1,0,0});
        for(int t=0;t<=(16-l-m)/2;++t)for(int i=m%2;i<=l-m;i+=2)ids.push_back({2,t,i});
        auto h=congruence(matrix(block.transform(dir)),matrix(block.dense(dir)),s.t,s.x,-1);
        need(h.size()==ids.size(),"admissible tuples");
        for(int i=m%2;i<=l-m;i+=2)for(int j=m%2;j<=l-m;j+=2){
            ++signatures;
            struct Piece {int a,b;unsigned key;int degree;Z coefficient;};
            vector<Piece> pieces;
            frames.at({l,m,i,j}).terms([&](Exp e,const Q& q){
                int w=e[0],x=e[1],y=e[2],z=e[3];
                auto coeff=lift(q,s.f);
                for(const auto& [d,c]:leg({l-i-w-y,m+i-x-z,l-j-w-x,m+j-y-z}))
                    pieces.push_back({int(d[0]),int(d[1]),pack(e),sumdeg(e),c*coeff});
            });
            for(int p=0;p<int(ids.size());++p)for(int r=0;r<int(ids.size());++r){
                auto [a,t,I]=ids[p];auto [b,g,J]=ids[r];
                if(i!=I||j!=J)continue;
                ++entries;
                const Z& h0=get(h,p,r);
                if(h0==0)continue;
                for(auto& v:pieces){
                    need(v.a+t+v.b+g+v.degree<=16,"degree 16");
                    auto& y=raw[{a,b,v.a+t,v.b+g,v.degree}][v.key];
                    mpz_addmul(y.get_mpz_t(),h0.get_mpz_t(),v.coefficient.get_mpz_t());
                }
            }
        }
    }
    need(signatures==int(frames.size()),"oriented frames");
    trace("admissible tuple products",entries,"orientations",signatures,"groups",raw.size());
    return raw;
}
// Replace coordinates i,j by their sum and difference. This is a polynomial map,
// with no division by a length or a test for linear independence.
inline IntTerms pairMap(const IntTerms& in,int i,int j){
    IntTerms r;
    for(const auto& [key,h]:in)if(h!=0){
        Exp e=unpack(key);int a=e[i],b=e[j];
        for(int t=0;t<=a+b;++t){
            long c=0;
            for(int k=0;k<=b;++k)c+=(k%2?-1:1)*binom(b,k)*binom(a,t-k);
            if(c){e[i]=a+b-t;e[j]=t;accum(r[pack(e)],h,c);}
        }
    }
    return r;
}
inline void expand(Groups& groups,const Scales& s,Residual& target){
    auto maps=unions();Z adjust=s.v*s.v*s.w;
    int valid=0;
    for(auto& [desc,v]:groups){
        auto [a,b,i,j,k]=desc;
        if(target.parity&&(a!=2||b!=2)){v.clear();continue;}
        // (p+r,p-r,q+s,q-s) followed by p=a+b, r=c+d, q=a-b, s=c-d.
        v=pairMap(v,0,1);v=pairMap(v,2,3);v=pairMap(v,0,2);v=pairMap(v,1,3);
        for(auto& [key,h]:v)if(h!=0){
            Exp x=unpack(key);need(sumdeg(x)==k&&x[4]==0&&x[5]==0,"heterogeneous cross polynomial");
            Exp e={ulong(i),ulong(j),x[0],x[2],x[1],x[3]};
            Z q=h*adjust;
            for(auto& map:maps)if(map.a==a&&map.b==b){
                unsigned z=map(e);
                if(target.accepts(map.order,z))target.coeff[map.order][z]+=q;
            }
            ++valid;
        }
        v.clear();
    }
    trace("angular groups expanded",valid);
}
inline void compareExport(const fs::path& dir,const Residual& R,int k,const Z& den){
    need(k==2||k==3,"export order");string label="p"+to_string(k);
    ifstream f(dir/(label+"_published.poly"));
    for(int i=0;i<3;++i)need(row(f).starts_with("# "),"export header");
    int n=k*(k-1)/2,nt=k==2?15:962;
    need(row(f)==label+" 1"&&row(f)=="nvars "+to_string(n)&&row(f)=="nterms "+to_string(nt),"export shape");
    set<unsigned> seen;
    for(int t=0;t<nt;++t){
        std::istringstream s(row(f));Q q=frac(word(s,34001),false);Exp e{};
        for(int i=0;i<n;++i)e[i]=integer(word(s,2),0,16);
        end(s);need(sumdeg(e)<=16&&q!=0&&seen.insert(pack(e)).second,"export degree or duplicate");
        need(R.coeff[k].at(pack(e))==lift(q,den),"zonal differs from "+label);
    }
    need(row(f)=="end"&&f.peek()==std::istream::traits_type::eof()&&!f.bad(),"export trailer");
    for(const auto& [e,q]:R.coeff[k])need(q==0||seen.count(e),"missing export coefficient");
    trace("PASS compared every",label,"coefficient",nt);
}
inline void angular(const fs::path& dir,const fs::path& exports,const Scales& s,
                    const FrameTable& table,Residual& R){
    auto raw=rawFrames(dir,s,table);
    expand(raw,s,R);
    if(!R.parity){
        Z d=s.denominator();
        R.coeff[0][0]-=24*d;R.coeff[1][0]+=d;
        R.finish(0);R.finish(1);
        compareExport(exports,R,2,d);compareExport(exports,R,3,d);
    }
}
}
