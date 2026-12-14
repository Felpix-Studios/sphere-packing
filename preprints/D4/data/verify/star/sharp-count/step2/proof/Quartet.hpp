#pragma once
#include "Angular.hpp"
namespace d4 {
inline const array<string,5> tags={"triv","sign","two","std","stdsign"};
inline const int copies[5]={1,1,2,3,3};
inline const int widths[9][5]={{},{},{5,0,4,4,1},{11,2,10,12,5},
    {22,5,24,29,16},{40,13,50,63,40},{72,29,95,124,87},{120,57,171,228,171},{195,103,292,395,312}};
struct Factor {
    string id;int degree;Poly polynomial;
};
inline vector<Factor> weights4(const Q& cap){
    vector<Poly> angles,minor;
    Poly det=1;
    for(const Poly& x:X){
        angles.push_back((x+1)*(cap-x));det-=x*x;
    }
    for(int a=0;a<4;++a)for(int b=a+1;b<4;++b)for(int c=b+1;c<4;++c){
        auto& u=X[edge(a,b)];auto& v=X[edge(a,c)];auto& w=X[edge(b,c)];
        auto t=2*u*v*w;
        minor.push_back(1-u*u-v*v-w*w+t);det+=t;
    }
    // Three products of opposite edges. Four-cycles have two orientations.
    auto& [x,y,z,u,v,w]=X;
    auto p=x*w,q=y*v,r=z*u;
    det+=p*p+q*q+r*r-2*(p*q+p*r+q*r);
    vector<Factor> factors={{"one",8,1},{"det4",6,det}};
    auto elementary=[&](string key,const Polys& a,int deg){
        Polys co(a.size()+1);co[0]=1;int run=0;
        for(auto& x:a)for(int i=++run;i>0;--i)co[i]+=x*co[i-1];
        for(int i=1;i<=run;++i)factors.push_back({key+to_string(i),(16-deg*i)/2,co[i]});
    };
    elementary("es",angles,2);elementary("em",minor,3);
    need(factors.size()==12,"quartic multipliers");return factors;
}
struct Col4 {
    Exp e;
    vector<pair<int,long>> entries;
};
using Rows4=vector<Col4>;
inline vector<Rows4> readBasis4(J f,int type){
    vector<Rows4> result;
    for(J col:items(field(f,tags[type]),copies[type])){
        set<Exp> seen;
        Rows4 out;
        for(J r:items(col,1,3003)){
            auto a=items(r,2);Exp exp{};int j=0;
            for(J p:items(a[0],6))exp[j++]=num(p,0,8);
            need(sumdeg(exp)<=8&&seen.insert(exp).second,"S4 degree or duplicate tensor");
            Col4 c{exp,{}};int k=-1;
            for(J e:items(a[1],1,32)){
                auto b=items(e,2);int i=num(b[0],0,widths[8][type]-1);
                Z val=znum(b[1],57);need(i>k&&val!=0&&abs(val)<=(Z(1)<<56),"S4 basis order or coefficient");
                k=i;c.entries.emplace_back(i,val.get_si());
            }
            out.push_back(std::move(c));
        }
        result.push_back(std::move(out));
    }
    return result;
}
// Expand each whole column in ordinary integer powers before applying the Gram.
inline const map<unsigned,vector<pair<unsigned,long>>>& products8(){
    static const auto m=[](){
        map<unsigned,vector<pair<unsigned,long>>> m;
        array<Polys,6> t;for(int k=0;k<6;++k)t[k]=recursion(X[k],8,'T');
        Exp a{};
        std::function<void(int,int,const Poly&)> go;
        go=[&](int k,int left,const Poly& w){
            if(k==6){
                auto& row=m[pack(a)];
                w.terms([&](const Exp& e,const Q& h){
                    need(h.get_den()==1&&abs(h)<10000,"integer Chebyshev column");
                    row.emplace_back(pack(e),h.get_num().get_si());
                });
                return;
            }
            for(int i=0;i<=left;++i){a[k]=i;go(k+1,left-i,w*t[k][i]);}
        };
        go(0,8,Poly(1));need(m.size()==3003,"tensor support");return m;
    }();
    return m;
}
inline Poly integralQuad(const Mat& h,const Rows4& rows,int d){
    const int n=h.n;
    const auto& t=products8();vector<IntTerms> u(n);
    for(const auto& [e,entries]:rows)if(sumdeg(e)<=d){
        const auto& p=t.at(pack(e));
        for(const auto& [index,c]:entries)if(index<n){
            for(auto& [key,k]:p)u[index][key]+=Z(c)*k;
        }
    }
    // Put nonzero column coefficients in a dense work array with a sparse index.
    std::unordered_map<unsigned,int> slot;int length=0;
    for(auto& a:u)for(auto& [e,x]:a)if(x!=0&&slot.emplace(e,length).second)++length;
    need(length>0&&length<=3003,"S4 column width");
    vector<Exp> exponents(length);for(auto [e,i]:slot)exponents[i]=unpack(e);
    vector<vector<pair<int,Z>>> b(n);
    for(int i=0;i<n;++i)for(auto& [e,z]:u[i])if(z!=0)b[i].emplace_back(slot.at(e),z);
    Poly v;vector<Z> col(length);Z g;
    for(int i=0;i<n;++i){
        for(auto& a:col)a=0;
        for(int j=0;j<=i;++j){
            g=h.at(i,j);if(j!=i)g*=2;
            for(auto& [r,w]:b[j])mpz_addmul(col[r].get_mpz_t(),g.get_mpz_t(),w.get_mpz_t());
        }
        Poly y;
        for(int j=0;j<length;++j)if(col[j]!=0)y.push(exponents[j],col[j]);
        y.finish(1);v+=Poly::from(u[i])*y;
    }
    v.check(2*d,6);return v;
}
inline Poly rawSos4(const Files& f,const Grams& g){
    shape(f.sos["basis"],set<string>(tags.begin(),tags.end()));
    array<vector<Rows4>,5> table;
    for(int i=0;i<5;++i)table[i]=readBasis4(f.sos["basis"],i);
    Q half=f.j==2?rat(7,8):rat(20161L*20161L-100000000L,20161L*20161L);
    Basis axes;
    for(int i=0;i<6;++i)axes[i]=powers((X[i]+1)/half-1,16);
    Poly result;
    for(const auto& [id,d,h]:weights4(f.cap)){
        Poly part;
        for(int type=0;type<5;++type){
            int n=widths[d][type];if(!n)continue;
            auto& m=g.sos.get("sos4_"+id+"_"+tags[type],n);
            for(auto& r:table[type])part+=integralQuad(m,r,d);
        }
        // The weight is invariant. Perform the ordinary products before symmetrizing.
        result+=h*changeAxes(part,axes);
        if(id=="one"||id=="es6")trace("SOS4",f.j,id,"power terms",part.size());
    }
    g.sos.done();
    result=sym4(result)/(Z(1)<<304);result.check(16,6);
    trace("SOS4",f.j,"12 nonnegative weights, 58 blocks, power terms",result.size());
    return result;
}
// Image of t^n as a formal sum of T_k(y), where t = c+d*y.
// Multiplying T_j by y gives (T_(j-1) + T_(j+1))/2, with T_-1=T_1.
inline Polys toCheb(const Poly& y,const Q& c,const Q& d,int degree){
    Polys p;vector<Q> h(degree+2);h[0]=1;
    auto z=powers(y,degree);
    for(int i=0;i<=degree;++i){
        vector<Q> next(degree+2);Poly t;
        for(int j=0;j<=i;++j){
            t+=z[j].mul(h[j]);
            next[j]+=c*h[j];
            next[j+1]+=d*h[j]/2;
            next[std::abs(j-1)]+=d*h[j]/2;
        }
        p.push_back(std::move(t));h.swap(next);
    }
    return p;
}
inline Q L1(const Poly& q){
    Z n=0;q.integers([&](const Exp&,const Z& z){n+=abs(z);});return abs(q.content())*n;
}
inline Q quartet(const Files& f,const Grams& g,const Angular& k,Poly* correction=nullptr){
    const Poly S=rawSos4(f,g);
    const Poly residual=k.k4-k.faces+S;residual.check(16,6);
    need(residual.size()==74613,"physical coefficients");
    Basis forward,back;
    for(int i=0;i<6;++i){
        forward[i]=toCheb(X[i],(f.cap-1)/2,(f.cap+1)/2,16);
        back[i]=recursion(mapToUnit(X[i],-1,f.cap),16,'T');
    }
    Poly c=changeAxes(residual,forward);
    const Q e=L1(c);
    // The correction is e-P. Verify its coefficients against the actual
    // angular expansion after inversion, including the constant.
    Poly repair=changeAxes(Poly(e)-c,back);
    need(k.k4-k.faces-e+S+repair==0,"exact quartet residual");
    need(c.size()==74613&&e>0&&e<rat(1,1000000),"correction mass");
    for(auto p:vector<Perm>{{0,3,4,1,2,5},{1,0,2,3,5,4},{0,2,1,4,3,5}})
        need(c==c.relabel(p),"correction symmetry");
    if(correction)*correction=std::move(c);
    trace("IDENTITY",f.j,"all 74613 coefficients vanish, charge",e.get_d());return e;
}
inline void compareCorrection(const Poly& c,const Q& e,const Files& f,const fs::path& folder){
    string name=f.j==2?"direct.txt":"marked-"+to_string(f.j)+".txt";
    std::ifstream in(folder/name);need(bool(in),"missing correction");
    need(word(in)=="D4-CORRECTION-v1"&&rational(word(in))==f.cap&&word(in)=="16"&&word(in)=="3679"&&word(in)=="74613","correction header");
    Z d=bigInt(word(in)),n=bigInt(word(in));
    need(d>0&&n>0&&rat(n,d)==e,"stored quartet norm");
    Poly fromFile;Exp previous{};Z cost=0;int count=0;
    for(int row=0;row<3679;++row){
        Exp a{};for(auto& q:a)q=integer(word(in,3),0,16);
        need((!row||previous<a)&&sumdeg(a)<=16,"correction index");previous=a;
        int size=integer(word(in,3),1,24);Z z=bigInt(word(in));need(z!=0,"zero coefficient");
        set<Exp> orbit;
        for(const auto& perm:actions){
            Exp b{};for(int i=0;i<6;++i)b[i]=a[perm[i]];orbit.insert(b);
        }
        need(a==*orbit.begin()&&size==int(orbit.size()),"permutation count");
        for(const auto& b:orbit)fromFile.push(b,z);
        count+=size;cost+=size*abs(z);
    }
    end(in);fromFile.finish(rat(Z(1),d));
    need(cost==n&&count==74613&&fromFile==c,"full correction disagreement");
    trace("PASS_QUARTIC_COMPARISON",f.j,"3679 orbits",count,"exact coefficients");
}
} // namespace d4
