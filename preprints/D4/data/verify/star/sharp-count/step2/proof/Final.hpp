#pragma once
#include "Common.hpp"
namespace d4 {
// All summaries below are certificates only when computed from the polynomial signs.
using Mark=array<Q,7>; // c,q,b0,b1, net before order four, quartet norm, price floor
using Mass=array<Q,12>; // L,e1,base e2,delta e2,base e3,delta e3,e4,signed (zero), gamma,A,M,D
inline void count78(){
    // Degree-16 witness from D4_Global_Reduction_2026-11-05/count_certificates.json.
    const array<long,17> a={9999900000L,37839153227L,76550636951L,114617382215L,
        138818084351L,139678912705L,116446026628L,78168507600L,39255908116L,
        11783184298L,0,0,4277832495L,6908853196L,6002245948L,3192097209L,837355959L};
    long total=0;for(long x:a){need(x>=0,"coefficient sign");total+=x;}
    need(total<79*a[0]&&rat(total,a[0])==rat(392188040449L,4999950000L),"count ratio");
    // Direct expression for U_j. Rebase the resulting power polynomial
    // on 96 closed intervals, then convert to Bernstein degree sixteen.
    array<Q,17> p{};
    for(int j=0;j<=16;++j)for(int k=0;2*k<=j;++k)
        p[j-2*k]+=rat(a[j],j+1)*binom(j-k,k)*(1L<<(j-2*k))*(k%2?-1:1);
    for(int i=0;i<96;++i){
        array<Q,17> left,step,q{};left[0]=step[0]=1;
        for(int j=1;j<=16;++j){left[j]=left[j-1]*rat(7*i-384,384);step[j]=step[j-1]*rat(7,384);}
        for(int j=0;j<=16;++j)for(int k=0;k<=j;++k)
            q[k]+=p[j]*binom(j,k)*left[j-k]*step[k];
        for(int j=0;j<=16;++j){
            Q b=0;for(int k=0;k<=j;++k)b+=q[k]*rat(binom(j,k),binom(16,k));
            need(b<0,"78-site Bernstein sign");
        }
    }
    cout<<"PASS angular cap=3/4 degree=16 pieces=96 count<=78\n";
}
inline Ball cap(const Ball& u,const Ball& v){return (sq(u)+sq(v)-4)/(2*u*v);}
inline void marked(const Mark& m,int j){
    const Q C=j?rat(257423,500000):rat(50641,100000);
    const Q W=j?rat(1,5):rat(2,25);
    const Q B=j?rat(70741,100000):rat(70717,100000);
    const Q B1=j?rat(59407,100000):rat(62036,100000);
    need(m[0]==C&&m[1]==W&&m[2]==B&&m[3]==B1,"marked parameters");
    const Ball c=C,q=W,b=B,b1=B1;
    const Ball net=m[4],e=m[5],v=m[6];
    const Ball L=j?val(13559,100000):val(6668,100000);
    const Ball V=j?val(-155143,1000000):val(-72149,1000000);
    need(0<net&&net<1&&m[5]>=0&&v<0&&V<v&&L<net-10626*e,"price or correction");
    const Ball R=root(8,2),g=R-2;
    need(cap(4*c,R)<b&&cap(4*c,R-g*root(q,3))<b1&&b1<b,"mixed secant");
    need(54<sq(val(734847,100000))&&sq(c)<val(1,2),"Cauchy and projection");
    const Ball s=(4*c-1)/3;
    const array<Ball,5> a={val(18,25)-(val(11,15)+val(9,25))*s,
        val(9,25)-val(39,25)*s+val(3,5)*(val(11,5)-s),
        val(2,3)*(val(39,25)-val(11,5)*s)+val(4,7),val(2,5)*(val(11,5)-s),val(8,35)};
    for(auto& u:a)need(0<u,"Legendre sign");
    need(val(128,25)*(1-s)<10*a[0],"ten-neighbor exclusion");
    auto H=[&](Ball d){return g*(1-root(1-d,3));};
    const Ball eps=val(1,100000);
    const Ball t=val(49,20000),u=val(9,100),z=val(1,5);
    if(!j){
        const Ball r=val(50017,25000),a0=val(5,16);
        need(2+H(t)<r&&r<val(52,25)&&r<4*c,"actual pole outside first 24");
        need(cap(r,val(68,25))<b+(b1-b)*a0,"actual pole latitude");
        Ball gain=L+(1-sq(a0))*V-9*(r-2)/4;
        need(val(46,1000000)<gain,"pole gain");
        cout<<"POLE 5/16 gain="<<gain<<"\n";
    }
    const vector<Ball> knots=j?vector<Ball>{u,z}:vector<Ball>{t,q+eps,u};
    for(size_t k=0;k<knots.size();++k){
        const Ball d=knots[k];
        need(eps<d&&2+H(d)<4*c&&(!k||knots[k-1]<d),"angular interval");
        Ball n=(!j&&k>=1)?Ball(1):root(sq((d-eps)/q),3);
        if(j||!k)need(0<n&&n<1,"amplitude");
        Ball margin=L+(1-n)*V-9*H(d)/4;
        need(0<margin,"concavity gain");
        cout<<"MARKED "<<j<<" D="<<d<<" gain="<<margin<<"\n";
    }
}
inline void dispersion(const Mass& m){
    for(const auto& q:m)need(q>=0,"mass cost sign");
    need(m[0]>0&&m[7]==0,"mass sign or signed completion");
    const Ball L=m[0],e1=m[1],e20=m[2],d2=m[3],e30=m[4],d3=m[5],e4=m[6];
    const Ball eps=val(1,1000000),gamma=m[8],A=m[9],M=m[10],D=m[11];
    const Ball beta=72*d2+val(288,22)*d3;
    const Ball C=gamma*78/24+24*A+val(288,22)*M+2304*D;
    const Ball base=L+78*e1+288*e20+val(2304,22)*e30+13824*e4;
    need(beta<1,"cost absorption");
    need(m[3]==0&&m[5]==0,"uniform cost");
    Ball high=base+eps*C;
    need(high+eps<val(8,25),"dispersion contradiction");
    cout<<"DISPERSION mass24="<<base/(1-beta)<<" C="<<C<<" slope="<<beta
        <<" upper="<<high<<" lower="<<val(8,25)-eps<<"\n";
}
} // namespace d4
