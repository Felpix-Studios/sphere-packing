// Domain controls on actual separated stars. These checks do not prove a uniform bound.
#include "Marked.hpp"
#include "Direct.hpp"
namespace stars {
using namespace d4;
struct K {
    Q a,b; // a + sqrt(2)b
    K():a(0),b(0){}
    K(long x):a(x),b(0){}
    K(Q u,Q v=0):a(u),b(v){}
    template<class A,class B>K(const __gmp_expr<A,B>& v):a(v),b(0){}
    int sign()const{
        if(b==0)return sgn(a);
        if(a==0||sgn(a)==sgn(b))return sgn(b);
        Q t=a*a-2*b*b;need(t!=0,"irrational square control");
        return sgn(a)*sgn(t);
    }
    friend K operator+(const K&x,const K&y){return {x.a+y.a,x.b+y.b};}
    friend K operator-(const K&x,const K&y){return {x.a-y.a,x.b-y.b};}
    friend K operator*(const K&x,const K&y){return {x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a};}
    friend bool operator==(const K&x,const K&y){return x.a==y.a&&x.b==y.b;}
    friend bool operator<(const K&x,const K&y){return (x-y).sign()<0;}
    friend bool operator<=(const K&x,const K&y){return (x-y).sign()<=0;}
    friend std::ostream& operator<<(std::ostream& s,const K&x){return s<<x.a.get_d()+std::sqrt(2.)*x.b.get_d();}
};
const K R(0,2),a0(0,rat(1,2)),gi(rat(1,2),rat(1,2));
K cubeK(K x){return x*x*x;}
K weight(K d){need(2<=d&&d<=R,"illegal radius");return cubeK((R-d)*gi);}
using Vec=array<K,4>;
K dot4(const Vec& p,const Vec& q){
    K sum;for(int i=0;i<4;++i)sum=sum+p[i]*q[i];return sum;
}
struct Site {K radius;Vec u;};
int symbol(K t){
    if(t==a0)return 3;
    if(t==0-a0)return -3;
    for(int i:{-4,-2,0,2})if(t==rat(i,4))return i;
    throw std::runtime_error("unexpected physical cosine");
}
K from(int s){
    if(std::abs(s)==3)return s<0?0-a0:a0;
    need(s==-4||s==-2||s==0||s==2,"symbol");
    return K(rat(s,4));
}
using Tri=array<int,3>;
struct Patterns{
    vector<Site> p;
    vector<vector<int>> t;
    map<Tri,int> PPQ,PQQ,PPP;
    int pairs=0,ties=0;
    Patterns(K d,K r){
        need(2<=d&&d<=r&&r<=R&&(R-2)*gi==1,"ordered radii");
        for(int i=0;i<4;++i)for(int j=0;j<i;++j)for(int s:{-1,1})for(int u:{-1,1}){
            Vec v{};v[i]=s*a0;v[j]=u*a0;p.push_back({d,v});
        }
        for(int i=0;i<4;++i)for(int s:{-1,1}){
            Vec v{};v[i]=s;p.push_back({r,v});
        }
        for(int mask=0;mask<16;++mask){
            Vec v{};for(int i=0;i<4;++i)v[i]=rat(2*((mask>>i)&1)-1,2);p.push_back({r,v});
        }
        need(p.size()==48,"star count");t.assign(48,vector<int>(48));
        for(int i=0;i<48;++i){
            need(dot4(p[i].u,p[i].u)==1,"nonunit");
            for(int j=0;j<i;++j){
                K x=p[i].radius,y=p[j].radius,c=dot4(p[i].u,p[j].u);
                K s=x*x+y*y-2*x*y*c;
                need(4<=s,"separation");++pairs;ties+=s==4;
                int key=symbol(c);need(c==from(key),"angle decoding");
                t[i][j]=t[j][i]=key;
            }
        }
        for(int i=0;i<24;++i)for(int j=0;j<i;++j){
            need(t[i][j]<=2,"inner cap");
            for(int k=0;k<j;++k)++PPP[{t[i][j],t[i][k],t[j][k]}];
            for(int k=24;k<48;++k)++PPQ[{t[i][j],t[i][k],t[j][k]}];
        }
        for(int i=24;i<48;++i)for(int j=24;j<i;++j){
            need(t[i][j]<=2,"outer cap");
            for(int k=0;k<24;++k)++PQQ[{t[i][j],t[i][k],t[j][k]}];
        }
        need(pairs==1128,"pair count");
    }
};
K eval(const Poly& p,const Tri& s){
    p.check(16,3);Z a=0,b=0;
    p.integers([&](Exp e,const Z& q){
        int shift=16,irr=0,minus=0;
        for(int i=0;i<3;++i)if(e[i]){
            if(!s[i])return;
            if(s[i]<0)minus+=e[i];
            if(std::abs(s[i])!=4)shift-=e[i];
            if(std::abs(s[i])==3)irr+=e[i];
        }
        Z c=q<<(shift+irr/2);
        (irr%2?b:a)+=(minus%2?-c:c);
    });
    return K(Q(a)*p.content()/65536,Q(b)*p.content()/65536);
}
void interval(K x,const Q& e){need(0-e<=x&&x<=e,"residual on actual Gram");}
void checkTri(Tri s,K c,K b){
    auto [t,x,y]=s;
    need(from(t)<=c&&from(x)<=b&&from(y)<=b,"triple cap");
    need(0<=eval(determinant3(),s),"Gram minor");
}
void tested(const fs::path& dir,const FrameTable& frames,int row){
    // P is a regular shell. Q consists of the 24 dual hole directions slightly inside the rim.
    const K d=row?K(rat(4003,2000)):K(rat(2501,1250));
    const K r=R-rat(1,10000000);
    Patterns star(d,r);
    K D=24*(1-weight(d)),T=24*weight(r);
    need((row?K(rat(2,25)):K(rat(3,1000)))<D&&D<(row?K(rat(4,25)):K(rat(2,25))),"inner loss band");
    // The outer mass is small. No application of a mass-24 summation is permitted.
    need(0<T&&T<D-rat(1,100000),"subcritical mass");
    Files f(dir,row);Grams gs(f);Angular k(frames,f,gs);
    auto& G=gs.low;J data=f.low;
    const Q c=f.cap,b=row?rat(70741,100000):rat(70717,100000),
             b1=row?rat(59407,100000):rat(62036,100000),q=row?rat(1,5):rat(2,25);
    const Q a=rat(1,10000000),near=row?rat(1,400):rat(1,2000);
    need(cubeK(a)*q<weight(r)&&24*near*near<1&&a<near&&a0<b+(b1-b)*near&&b1<a0,"nonzero amplitudes");
    need(T<D&&24*a*a<rat(1,1000000)&&T<q*near*near*near,"amplitude roles");
    auto& t=X[0];auto& x=X[1];auto& y=X[2];
    Tensors T0(c,b);Poly sx=T0.square(G,field(data,"tensor"));
    auto tensor=[&](Q u){
        Poly p=capSlack(x,u)*sx;return p+p.tri(0,2,1);
    };
    auto A0=T0.slack(G,field(data,"mixed"),"SA0",false);
    auto A1=T0.slack(G,field(data,"mixed"),"SA1",false);
    auto B=Tensors(rat(3,4),b).slack(G,field(data,"mixed"),"SB",false);
    auto pure=Tensors(c,c).slack(G,field(data,"base"),"S3",true);
    const Poly V=Tsum(qs(field(data,"v"),17),mapToUnit(t,-1,c));
    const Poly diag=transverseForm(G,"F",1,x,x,b,b,1,1);
    const Poly global=globalEntry(G,t,1,1);
    const Q eta=G.get("eta",1)(0,0),zeta=G.get("zeta",1)(0,0),qdiag=global.value({1});
    const Poly common=transverseForm(G,"F",y,t,x,c,b,0,1)+globalEntry(G,x,0,1)/23;
    const Poly rawB=transverseForm(G,"F",t,x,y,b,b,1,1)+global/24-zeta+k.extraQQ/12;
    auto raw=[&](int bit){
        const string key=bit?"B":"A";
        Poly pivot=transverseForm(G,key,t,x,y,b,b,0,0,false);
        Poly leg=common+(transverseForm(G,key,1,x,x,b,b,0,0,false)+bit*diag)/46;
        return pivot+leg+leg.tri(0,2,1)+bit*qdiag/552-eta-bit*V+k.extraMix+bit*k.extraDiag/276;
    };
    const Poly raw0=raw(0),raw1=raw(1),s0=tensor(b),s1=tensor(b1);
    const Poly actual=tensor(b+(b1-b)*a),high=tensor(b+(b1-b)*near);
    need(actual==(1-a)*s0+a*s1&&high==(1-near)*s0+near*s1,"amplitude interpolation");
    int rejected=0,ppp=0,ppq=0,pqq=0;
    for(auto [s,n]:star.PPP){
        checkTri(s,c,c);need(0<=eval(pure,s),"pure slack");ppp+=n;
    }
    for(auto [s,n]:star.PPQ){
        checkTri(s,c,b);checkTri(s,c,b+(b1-b)*near);
        const K x0=eval(A0,s),x1=eval(A1,s),x=eval(actual,s),y=eval(high,s);
        need(0<=x0&&0<=x1&&0<=x&&0<=y,"PPQ actual slack");
        if(eval(s1,s)<0)rejected+=n;
        for(Q u:{a,near}){
            K z=(1-u)*(eval(raw0,s)+x0)+u*(eval(raw1,s)+x1)+(u==a?x:y);
            interval(z,rat(1,10000000));
        }
        ppq+=n;
    }
    for(auto [s,n]:star.PQQ){
        checkTri(s,rat(3,4),b);K z=eval(B,s);need(0<=z,"PQQ slack");
        interval(eval(rawB,s)+z,rat(1,10000000));pqq+=n;
    }
    need(ppp==2024&&ppq==6624&&pqq==6624&&rejected>0,"domain control coverage");
    trace("REAL_MARKS",row,"D",D,"T",T,"pairs",star.pairs,"PPP",ppp,"PPQ",ppq,"PQQ",pqq,
          "negative S_X(1)",rejected,"legal actual violations",0);
}
void boundary(){
    // Four-vector placements are (d,0,0,0), (d*t,d*sqrt(1-t^2),0,0), (0,0,2,0).
    // Thus t = 1 - 2/d^2 is attained and the first pair touches exactly.
    Patterns equality(2,R);
    need(weight(2)==1&&weight(R)==0&&equality.ties==240,"regular shell and zero rim");
    bool bad=false;
    try{Patterns illegal(2,R-rat(1,10000000));}catch(std::runtime_error& e){bad=string(e.what())=="separation";}
    need(bad,"outward monotonicity control");
    for(const Q& d:{Q(2),rat(52,25),rat(21,10),rat(68,25)}){
        Q t=1-2/(d*d);need(2*d*d*(1-t)==4&&d*d+4>=4&&0<t&&t<rat(3,4),"contact realization");
        K w=weight(d),p=1-w,mean=(d-2)*gi;
        need(0<=p-mean*(3*w+p),"tilt dominates");
        K z=K(0);for(int i=0;i<=1;++i)for(int j=0;j<=1;++j){
            K cap=(i+j==2?K(rat(3,4)):i+j==1?K(Rplus/4):K(rat(1,2)));
            z=z+(i?p:w)*(j?p:w)*rat(1,(i?3:1)*(j?3:1))*(1+t)*(cap-t);
        }
        need(0<=z,"signed expectation");
        if(d>2)need(z.sign()>0&&rat(1,2)-t<0&&p.sign()>0&&w.sign()>0,"bad bit control");
        else need(z==0,"exact contact zero");
        trace("CONTACT",d,"expected factor",z,"raw 00 negative",int(t>rat(1,2)));
    }
}
}
int main(int argc,char** argv){
    try{
        d4::need(argc==2,"usage: physical JOBS");flint_set_num_threads(1);
        stars::boundary();auto table=d4::buildFrames();
        for(int row:{0,1})stars::tested(argv[1],table,row);
        std::cout<<"PASS_REAL_STARS two=48 sites PPQ=13248 PQQ=13248 contacts=4 equality=24 rim=24\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<"REJECT "<<e.what()<<'\n';return 1;}
}
