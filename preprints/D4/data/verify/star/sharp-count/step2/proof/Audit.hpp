#pragma once
#include "Direct.hpp"
#include "Marked.hpp"
#include "Grid.hpp"
namespace d4 {
inline Q rootDown(const Q& u,int degree){
    need(u>=0&&degree>0,"exact root");
    Z d=Z(1)<<160,p=(u.get_num()<<(160*degree))/u.get_den(),q;
    mpz_root(q.get_mpz_t(),p.get_mpz_t(),degree);
    Q a=rat(q,d),b=rat(q+1,d);
    need(rationalPower(a,degree)<=u&&u<rationalPower(b,degree),"integer root enclosure");
    return a;
}
inline Q capRat(const Q& r,const Q& d){return (r*r+d*d-4)/(2*r*d);}
inline void exactMarked(const Mark& a,int row){
    auto [c,q,b,b1,net,err,v]=a;
    Q loss=net-10626*err;
    const Q x=rat(49,20000),y=rat(9,100),z=rat(1,5),eps=rat(1,100000);
    auto H=[&](const Q& d)->Q{return (Rplus-2)*(1-rootDown(1-d,3));};
    Q dmax=4*c;
    need(dmax<rat(21,10)&&2+H(row?z:y)<dmax,"cap on nearest sites");
    need(capRat(dmax,Rplus)<b&&capRat(dmax,Rplus-(Rplus-2-Rerr)*rootDown(q,3))<b1,"exact secants");
    Q s=(dmax-1)/3;auto& t=X[0];
    const Poly F=(t-s)*(t+1)*(t+rat(3,5)).power(2);
    auto P=recursion(t,4,'P');Poly rem=F;Q lead=0;
    for(int i=4;i>=0;--i){
        Q x=0,y=0;
        rem.terms([&](const Exp& e,const Q& v){if(int(e[0])==i)x+=v;});
        P[i].terms([&](const Exp& e,const Q& v){if(int(e[0])==i)y+=v;});
        need(x>0&&y>0,"Legendre coefficient");
        lead=x/y;rem-=P[i]*lead;
    }
    need(rem==0&&F.value({1})<10*lead&&2*c*c<1,"projected neighbors");
    if(!row){
        const Q r=rat(50017,25000),a=rat(5,16);
        need(H(x)<r-2&&r<rat(52,25)&&capRat(r,rat(68,25))<b+(b1-b)*a,"actual pole");
        need(loss+(1-a*a)*v>9*(r-2)/4,"actual pole comparison");
    }
    vector<Q> knots=row?vector<Q>{y,z}:vector<Q>{x,q+eps,y};
    for(Q d:knots){
        Q n=std::min(Q(1),rootDown(rationalPower((d-eps)/q,2),3));
        need(v<0&&loss+(1-n)*v>9*H(d)/4,"exact marked inequality");
    }
    trace("PASS_EXACT_MARK",row,"net",loss.get_d());
}
inline void exactDispersion(const Mass& a){
    auto [L,e1,e2,d2,e3,d3,e4,v,gamma,A,M,D]=a;
    need(v==0&&d2==0&&d3==0&&L>0,"dispersion model");
    for(auto& x:a)need(x>=0,"dispersion signs");
    Q c=gamma*78/24+24*A+288*M/22+2304*D;
    Q b=L+78*e1+288*e2+2304*e3/22+13824*e4;
    need(c<rat(47922528,1000)&&b<rat(254675,1000000)&&b+c/1000000<rat(302598,1000000),"dispersion budget");
    auto& h=X[0];auto& k=X[1];auto& m=X[2];
    Poly w=(1-h).power(3),p=1-w;
    need(p-h*(3*w+p)==h*h*(1-h)*(3-2*h),"tilted expectation");
    // Coefficients of each face, pair and singleton in the signed residual.
    // h is the sum of weights already used, k the shortfall, m the transfer.
    need((24-h)*m-(24-k-h)*m==k*m,"face discrepancy");
    need(((24-k-h)*m-(24-h)*m)/22==-k*m/22,"pair discrepancy");
    need((24-k-h)*m-(24-h)*m==-k*m,"singleton discrepancy");
    trace("PASS_EXACT_MASS","C",c.get_d(),"upper",Q(b+c/1000000).get_d());
}
inline Partition fullPartition(){
    Partition p;
    for(int g=0;g<2560;++g){
        int a=16640000+2000*g;p.push_back({a,a+2000,1});
    }
    need(p.front()[0]==first&&p.back()[1]==last,"generated partition");return p;
}
struct Result {
    Mark i,ii;Mass mass;
    void emit(std::ostream& f)const{
        f<<"D4-BOUNDS-v1 224\nI";for(auto& q:i)f<<" "<<q;
        f<<"\nII";for(auto& q:ii)f<<" "<<q;
        f<<"\nmass";for(auto& q:mass)f<<" "<<q;f<<"\n";
    }
    void compare(const fs::path& old,const Partition& p)const{
        std::ifstream chain(old/"chain.txt");need(grid(chain)==p,"different closed partition");
        std::ostringstream text;emit(text);
        auto previous=readbytes(old/"budgets.txt",30000);
        if(previous!=text.str()){
            std::istringstream a(previous),b(text.str());
            string u,v;int n=0;
            while(a>>u&&b>>v){
                ++n;if(u!=v)throw std::runtime_error("budget field "+to_string(n)+" differs");
            }
            throw std::runtime_error("budget bytes");
        }
        trace("PASS_COMPARISON","identical 26 rational budget fields and chain");
    }
};
inline void audit(const fs::path& root,const fs::path& compare={}){
    gramControls();boundControls();count78();
    FrameTable frames=buildFrames();
    if(!compare.empty())matchFrames(frames,compare/"P");
    Result result;
    for(int j=0;j<3;++j){
        Files f(root,j);Grams g(f);Angular k(frames,f,g);Poly c;
        Q fee=quartet(f,g,k,&c);
        if(!compare.empty())compareCorrection(c,fee,f,compare);
        if(j==2){
            result.mass=directSigns(f,g,k,fee);
            exactDispersion(result.mass);dispersion(result.mass);
        }else{
            Mark a=markSigns(f,g,k,fee);
            exactMarked(a,j);marked(a,j);
            (j?result.ii:result.i)=a;
        }
        g.done();trace("PASS_PAYLOAD",j);
    }
    auto p=fullPartition();
    if(!compare.empty())result.compare(compare,p);
    cells(p);
    cout<<"PASS_HALF_B_CPP dimension=4 covers=local precision=224 grams=1013 coefficients=223839 cells=5120000 strict=23999999/1000000\n";
}
} // namespace d4
