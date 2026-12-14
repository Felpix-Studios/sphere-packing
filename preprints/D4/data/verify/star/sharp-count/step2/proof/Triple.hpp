#pragma once
#include "Bounds.hpp"
namespace d4 {
inline const int pureShape[9][3]={{},{},{},{},{},{16,4,18},{23,7,27},{31,11,39},{41,16,54}};
inline const int mixedShape[9][3]={{},{},{},{},{},{},{50,34,0},{70,50,0},{95,70,0}};
inline const array<string,3> types3={"triv","sign","std"};
using E3=array<int,3>;
inline E3 exponents3(const vector<J>& row,int degree){
    need(row.size()==3||row.size()==4,"3-variable monomial");
    E3 e={num(row[0],0,degree),num(row[1],0,degree),num(row[2],0,degree)};
    need(e[0]+e[1]+e[2]<=degree,"triple degree");return e;
}
inline Polys initial(const Polys& a,int n){
    need(n>0&&n<=int(a.size()),"prefix size");return Polys(a.begin(),a.begin()+n);
}
inline Poly capSlack(const Poly& t,const Q& cap){return (1+t)*(cap-t);}
inline Poly determinant3(){
    const auto& t=X[0];const auto& x=X[1];const auto& y=X[2];
    return 1-t*t-x*x-y*y+2*t*x*y;
}
inline Poly intervalSlack(const Bank& g,const string& key,int d){
    auto T=recursion(X[0],d,'T');
    return quad(g.get(key+"0",d+1),T)+(1-X[0]*X[0])*quad(g.get(key+"1",d),initial(T,d));
}
struct Tensors {
    Q tcap,xcap;
    array<Polys,3> T;
    mutable map<E3,Poly> cache;
    Tensors(const Q& c,const Q& b):tcap(c),xcap(b){
        for(int i=0;i<3;++i)T[i]=recursion(mapToUnit(X[i],-1,i?b:c),16,'T');
    }
    const Poly& mon(const E3& e)const{
        auto [it,add]=cache.try_emplace(e);
        if(add)it->second=T[0].at(e[0])*T[1].at(e[1])*T[2].at(e[2]);
        return it->second;
    }
    Poly square(const Bank& g,J tensor)const{
        Polys v;set<E3> seen;
        for(J p:items(tensor,120)){
            auto e=exponents3(items(p,3),7);need(seen.insert(e).second,"tensor repetition");
            v.push_back(mon(e));
        }
        return quad(g.get("SX",120),v);
    }
    Poly opposite(const Bank& g,int bit)const{
        Poly y;
        for(int parity=0;parity<2;++parity){
            Polys v;
            for(int i=0;i<=7;++i)for(int j=0;j<=7-i;++j)for(int k=j+parity;k<=7-i-j;++k){
                Poly f=mon({i,j,k});
                if(j!=k)f+=(parity?-1:1)*mon({i,k,j});
                v.push_back(std::move(f));
            }
            y+=quad(g.get("TC"+to_string(parity)+"_"+to_string(bit),int(v.size())),v);
        }
        y.check(14,3);need(y==y.tri(0,2,1),"opposite-bit symmetry");return y;
    }
    Poly slack(const Bank& g,J doc,const string& prefix,bool pure)const{
        need(!pure||tcap==xcap,"pure caps");
        const auto& h=pure?pureShape:mixedShape;
        auto l=capSlack(X[0],tcap),m=capSlack(X[1],xcap),n=capSlack(X[2],xcap);
        vector<Factor> list;
        if(pure)list={{"one",8,1},{"e1",7,l+m+n},{"e2",6,l*m+m*n+n*l},{"e3",5,l*m*n},{"det",6,determinant3()}};
        else list={{"one",8,1},{"edge",7,l},{"s",7,m+n},{"p",6,m*n},{"gram",6,determinant3()}};
        int types=pure?3:2;shape(doc,set<string>(types3.begin(),types3.begin()+types));
        Poly all;
        for(int i=0;i<types;++i){
            const string& kind=types3[i];
            for(J raw:items(field(doc,kind),i==2?2:1)){
                Polys rows;
                for(J row:items(raw,h[8][i])){
                    int d=pure?5:6;
                    while(d<=8&&int(rows.size())>=h[d][i])++d;
                    need(d<=8,"triple row dimension");
                    set<E3> seen;Poly v;
                    for(J data:items(row,1,165)){
                        auto r=items(data,4);E3 e=exponents3(r,d);
                        need(seen.insert(e).second,"duplicate triple basis entry");
                        v+=mon(e).mul(qnum(r[3]));
                    }
                    rows.push_back(std::move(v));
                }
                for(const auto& [id,d,mul]:list){
                    int length=h[d][i];
                    auto v=initial(rows,length);
                    all+=mul*quad(g.get(prefix+"_"+id+"_"+kind,length),v);
                }
            }
        }
        all.check(16,3);return pure?sym3(all):sym2(all);
    }
};
// Direct scaled Legendre polynomial from its binomial expansion. Endpoints
// use polynomial continuation and require no division by a column length.
inline Polys transverse(const Poly& t,const Poly& x,const Poly& y){
    auto A=powers(t-x*y,8),B=powers((1-x*x)*(1-y*y),4);
    Polys h;
    for(int k=0;k<=8;++k){
        Poly u;
        for(int j=0;2*j<=k;++j){
            long n=(j%2?-1:1)*binom(k,j)*binom(2*k-2*j,k);
            u+=A[k-2*j]*B[j]*rat(n,1L<<k);
        }
        h.push_back(std::move(u));
    }
    return h;
}
inline Polys leg(const Poly& x,const Q& cap){return recursion(mapToUnit(x,-1,cap),8,'P');}
inline Poly transverseForm(const Bank& g,const string& code,const Poly& t,
                     const Poly& x,const Poly& y,const Q& capx,const Q& capy,
                     int lx,int ly,bool doubled=true){
    auto A=leg(x,capx),B=leg(y,capy),P=transverse(t,x,y);
    Poly s;
    for(int k=0;k<=8;++k){
        int m=9-k;
        auto& H=g.get(code+to_string(k),doubled?2*m:m);
        s+=P[k]*dot(H,initial(A,m),initial(B,m),lx*m,ly*m);
    }
    s.check(16,3);return s;
}
inline Poly globalEntry(const Bank& g,const Poly& x,int j,int k,bool increase=false){
    auto u=recursion(x,16,'U');Poly total;
    for(int i=1;i<=16;++i)total+=g.get("U"+to_string(i),2)(j,k)*(u[i]/(i+1)+(increase?rat(1,23):Q(0)));
    return total;
}
inline Q markedFloor(const Files& f,const Poly& v){
    Json p(f.jobs/(f.j?"s2cp3/split.json":"s2axp1/interval.json"));
    if(!f.j)shape(p.root(),{"format","lower","quartet","index","c","v","start","end","q","b","bmin"});
    else shape(p.root(),{"format","lower","quartet","index","c","v","start","end","q","b","bmin","mode","maximum","N","M","triple"});
    need(str(p["format"])==(f.j?"splitAX1":"d4-marked-v1")&&qnum(p["c"])==f.cap,"minorant header");
    need(str(p["lower"])==f.lo.filename()&&str(p["quartet"])==f.qu.filename(),"minorant linkage");
    num(p["index"],3,3);
    need(qnum(p["q"])==(f.j?rat(1,5):rat(2,25))
            &&qnum(p["b"])==(f.j?rat(70741,100000):rat(70717,100000))
            &&qnum(p["bmin"])==(f.j?rat(59407,100000):rat(62036,100000)),"price parameters");
    // These two fields describe the old proposal. The actual interval proof
    // uses the larger ranges and endpoints checked in audit and Final.hpp.
    need(qnum(p["start"])==(f.j?rat(4,25):rat(107,2500))&&qnum(p["end"])==(f.j?rat(1,5):rat(9,100)),"proposal range");
    if(f.j)need(str(p["mode"])=="small"&&qnum(p["maximum"])==rat(1,5)&&qnum(p["N"])==1
              &&qnum(p["M"])==rat(734847,100000)&&qnum(p["triple"])==rat(1,500000),"second proposal");

    auto a=qs(p["v"],24);auto u=recursion(X[0],24,'U');
    Poly z=v;
    for(int i=1;i<=24;++i){
        need(a[i-1]>=0,"zonal multiplier");
        z-=(u[i]/(i+1)+rat(1,23))*a[i-1];
    }
    Q floor=276*floor1(z,-1,f.cap,24,8,true);
    Q ctrl=12*v.value({-1})+96*v.value({rat(-1,2)})+72*v.value({0})+96*v.value({rat(1,2)});
    need(floor<=ctrl,"regular 24-cell price");trace("PRICE",f.j,floor.get_d(),"24-cell",ctrl.get_d());
    return floor;
}
} // namespace d4
