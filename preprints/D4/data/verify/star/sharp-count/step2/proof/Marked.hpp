#pragma once
#include "Triple.hpp"
#include "Final.hpp"
namespace d4 {
inline Mark markSigns(const Files& f,const Grams& gs,const Angular& k,const Q& fee){
    need(f.j!=2,"marked inputs");
    const Q c=f.cap,b=f.j?rat(70741,100000):rat(70717,100000),
            b1=f.j?rat(59407,100000):rat(62036,100000),q=f.j?rat(1,5):rat(2,25);
    const Q M=rat(734847,100000);
    auto& t=X[0];auto& x=X[1];auto& y=X[2];
    auto& G=gs.low;J d=f.low;
    const Q L=qnum(field(d,"u")),eta=G.get("eta",1)(0,0),zeta=G.get("zeta",1)(0,0);
    const Q cost=eta*M+zeta*(M*M-1)/23;
    const Poly R=Tsum(qs(field(d,"r"),17),mapToUnit(t,-1,c));
    const Poly V=Tsum(qs(field(d,"v"),17),mapToUnit(t,-1,c));
    Q e2=0;
    for(int j=0;j<2;++j){
        const Q left=j?rat(1,2):Q(-1),right=j?c:rat(1,2);
        Poly u=(right+left+(right-left)*t)/2;
        Poly r=(R-V).sub({u})+(j?u-rat(1,2):Poly(0))-cost-L/276-intervalSlack(G,"S2_"+to_string(j)+"_",8);
        e2=std::max(e2,norm1(r));
    }
    trace("PAIR",f.j,e2.get_d(),"scalar",L.get_d(),cost.get_d());
    // Denote the edge opposite a pivot by t. Both off-diagonals of the
    // ordered half-sum give one copy, each diagonal gives one half.
    const Poly A=transverseForm(G,"F",t,x,y,c,c,0,0);
    const Poly D=transverseForm(G,"F",1,t,t,c,c,0,0);
    const Poly r=k.k2+R+globalEntry(G,t,0,0,true)+D;
    Poly PPP=22*k.k3+462*k.face;
    for(int i=0;i<3;++i)PPP+=(22*A+r).tri(i,(i+1)%3,(i+2)%3);
    PPP+=Tensors(c,c).slack(G,field(d,"base"),"S3",true);
    need(PPP==sym3(PPP),"pure marked symmetry");
    Q e3=box3(PPP,c,c,rat(1,500000),"PPP");
    Tensors mixed(c,b);auto sx=mixed.square(G,field(d,"tensor"));
    const Poly pairAtP=transverseForm(G,"F",y,t,x,c,b,0,1);
    const Poly diagQ=transverseForm(G,"F",1,x,x,b,b,1,1);
    const Poly globalPQ=globalEntry(G,x,0,1);
    const Poly globalQQ=globalEntry(G,t,1,1);
    const Q qdiag=globalQQ.value({1});
    Q eA=0;
    for(int u=0;u<=1;++u){
        const string code=u?"B":"A";
        Poly P=transverseForm(G,code,t,x,y,b,b,0,0,false);
        Poly diag=transverseForm(G,code,1,x,x,b,b,0,0,false);
        Poly one=pairAtP+(diag+u*diagQ)/46+globalPQ/23+capSlack(x,u?b1:b)*sx;
        P+=one+one.tri(0,2,1);
        P+=u*qdiag/552-eta-u*V+k.extraMix+u*k.extraDiag/276;
        P+=mixed.slack(G,field(d,"mixed"),"SA"+to_string(u),false);
        need(P==sym2(P),"one omitted symmetry");
        eA=std::max(eA,box3(P,c,b,rat(1,10000000),"PPQ-"+to_string(u)));
    }
    const Q Rcap=rat(3,4);
    Poly QQ=transverseForm(G,"F",t,x,y,b,b,1,1)+globalQQ/24-zeta+k.extraQQ/12;
    QQ+=Tensors(Rcap,b).slack(G,field(d,"mixed"),"SB",false);
    need(QQ==sym2(QQ),"two omitted symmetry");
    Q eB=box3(QQ,Rcap,b,rat(1,10000000),"PQQ");
    Q price=markedFloor(f,V),net=L-276*e2-92*e3-276*M*eA-12*(M*M-1)*eB;
    G.done();
    trace("MARKED_NET",f.j,net.get_d(),"price",price.get_d());
    return {c,q,b,b1,net,fee,price};
}
} // namespace d4
