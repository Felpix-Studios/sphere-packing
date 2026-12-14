#pragma once
#include "Triple.hpp"
#include "Final.hpp"
namespace d4 {
inline Q rimHigh(){
    Z d("1000000000000000000000000"),m=8*d*d,u;
    mpz_sqrt(u.get_mpz_t(),m.get_mpz_t());
    need(u*u<m&&(u+1)*(u+1)>m,"rim enclosure");
    return rat(u+1,d);
}
inline const Q Rplus=rimHigh(),Rerr=rat(Z(1),Z("1000000000000000000000000"));
inline Polys bernstein(const Poly& h,int d){
    Polys b;auto x=powers(h,d),y=powers(1-h,d);
    for(int i=0;i<=d;++i)b.push_back(binom(d,i)*x[i]*y[d-i]);
    Poly sum;for(auto& q:b)sum+=q;need(sum==1,"Bernstein partition");
    return b;
}
inline Poly allowanceAt(const Poly& h,const vector<Q>& a){
    auto v=bernstein(h,9);Poly y;need(a.size()==v.size(),"allowance");
    for(int i=0;i<10;++i)y+=v[i]*a[i];return y;
}
inline Q singletonSign(const Bank& g,const vector<Q>& a,const Q& L,const Q& gamma){
    const auto& x=X[0];const Poly h=(1+x)/2;
    auto vec=bernstein(h,6);Poly self;
    for(int i=1;i<=16;++i)self+=quad(g.get("U"+to_string(i),7),vec);
    const Poly w=(1-h).power(3),p=1-w;
    Poly raw=w*((24-w)*allowanceAt(h,a)-p+L/24)-w*w*self/2-gamma*(78*w/24-1);
    return norm1(raw-intervalSlack(g,"S1_",9),18);
}
using Price=array<Poly,3>;
inline Price pricesAt(const vector<Q>& v,const Poly& normalized){
    need(v.size()==51,"price vector");Price p;
    for(int j=0;j<3;++j)p[j]=Tsum(vector<Q>(v.begin()+17*j,v.begin()+17*(j+1)),normalized);
    return p;
}
inline Poly pivotDiagonal(const Bank& g,const Poly& t,const Poly& w,const Poly& v){
    // w is the pivot weight, v the repeated leg's weight.
    auto p=leg(t,rat(3,4));Poly r;
    for(int h=0;h<=8;++h){
        int d=9-h;Polys vec(2*d);
        for(int i=0;i<d;++i){vec[i]=v*p[i];vec[d+i]=(1-v)*p[i];}
        auto key="_"+to_string(h);
        const Poly y=w*quad(g.get("F0"+key,2*d),vec)+(1-w)*quad(g.get("F1"+key,2*d),vec);
        r+=y*(1-t*t).power(h);
    }
    return v*r/2;
}
inline Polys radialMap(int i){
    auto h=powers(X[i],9);Polys y;
    for(int j=0;j<=9;++j){
        Poly q;for(int k=j;k<=9;++k)q+=h[k]*binom(k,j);
        y.push_back(q/binom(9,j));
    }
    return y;
}
inline Q radialPair(const Bank& g,const Poly& k2,const vector<Q>& a,const vector<Q>& m,int side){
    // Angle coordinate in [-1,1], two physical radial parameters in [0,1].
    const auto& s=X[0];const auto& x=X[1];const auto& y=X[2];
    const Q l=side?rat(1,2):Q(-1),r=side?rat(3,4):rat(1,2);
    Poly t=(l+r+(r-l)*s)/2,w=(1-x).power(3),v=(1-y).power(3);
    auto M=pricesAt(m,mapToUnit(t,-1,rat(3,4)));
    Poly price=w*v*M[0]+((1-w)*v+(1-v)*w)*M[1]+(1-w)*(1-v)*M[2];
    auto P=(24-w-v)*price/22-w*v*k2.sub({t})-allowanceAt(x,a)-allowanceAt(y,a);
    auto U=recursion(t,16,'U'),left=bernstein(x,6),right=bernstein(y,6);
    for(int j=1;j<=16;++j)P-=U[j]*dot(g.get("U"+to_string(j),7),left,right)/(j+1);
    P-=pivotDiagonal(g,t,w,v)+pivotDiagonal(g,t,v,w);
    Poly rx=2+(Rplus-2)*x,ry=2+(Rplus-2)*y;
    const Poly gap=(rx*rx+ry*ry-4+16*Rerr-2*t*rx*ry)/8;
    auto B=bernstein(x,7),D=bernstein(y,7);int row=0;Poly mult;
    for(int i=0;i<=7;++i)for(int j=i;j<=7;++j){
        Poly b=B[i]*D[j];if(i!=j)b+=B[j]*D[i];
        mult+=b*intervalSlack(g,"c"+to_string(side)+"_"+to_string(row++)+"_",7);
    }
    need(row==36,"gap multipliers");P-=gap*mult;
    need(P==P.tri(0,2,1)&&P.degree(0)<=16&&P.degree(1)<=9&&P.degree(2)<=9,"radial pair polynomial");
    // Replace x^j,y^j by Bernstein coefficients, indexed by dummy powers.
    Basis change;change[0]=powers(s,16);change[1]=radialMap(1);change[2]=radialMap(2);
    auto coefficients=changeAxes(P,change,3);
    array<array<Poly,10>,10> tensor;
    coefficients.integers([&](Exp e,const Z& z){tensor[e[1]][e[2]].push({e[0]},z);});
    for(auto& q:tensor)for(auto& p:q)p.finish(coefficients.content());
    row=0;int dropped=0;Q largest=0;
    for(int i=0;i<=9;++i)for(int j=i;j<=9;++j){
        need(tensor[i][j]==tensor[j][i],"pair table symmetry");
        auto slack=intervalSlack(g,"S2_"+to_string(side)+"_"+to_string(row++)+"_",8);
        auto residual=tensor[i][j]-slack;
        Q cost=norm1(residual);
        if(cost>rat(1,1000000000)){
            Q direct=std::max(Q(0),Q(-floor1(residual,-1,1,16,15)));
            cost=std::min(cost,direct);
            if(cost>rat(1,10000000)){
                Q zero=std::max(Q(0),Q(-floor1(tensor[i][j],-1,1,16,15)));
                if(zero<cost){++dropped;cost=zero;}
            }
        }
        largest=std::max(largest,cost);
    }
    need(row==55,"pair coefficients");
    trace("RADIAL_PAIR",side,"55 symmetric coefficients, omitted",dropped,"maximum error",largest.get_d());
    return largest;
}
// An edge variable is indexed by its opposite site. In the angle table
// (12,13,23), the three opposite sites are (3,2,1).
inline Q directTriples(const Files& f,const Bank& g,const Angular& k,const vector<Q>& m){
    Tensors T(f.cap,f.cap);
    const auto& t=X[0];const auto& x=X[1];const auto& y=X[2];
    auto M=pricesAt(m,mapToUnit(t,-1,f.cap));
    const array<Q,3> caps={rat(1,2),Rplus/4,rat(3,4)};
    const array<Poly,2> weight={T.opposite(g,0),T.opposite(g,1)};
    map<Ind,Poly> H;
    for(int i=0;i<2;++i)for(int j=0;j<2;++j)for(int z=0;z<2;++z){
        H[{i,j,z}]=transverseForm(g,"F"+to_string(i)+"_",t,x,y,f.cap,f.cap,j,z);
    }
    for(auto& [a,p]:H)need(H.at({a[0],a[2],a[1]})==p.tri(0,2,1),"leg orientations");
    auto row=[&](Ind bits)->Poly{
        const int total=bits[0]+bits[1]+bits[2];
        Poly r=22*(21+total)*k.face;
        for(int i=0;i<3;++i){
            int j=(i+1)%3,z=(i+2)%3;
            int sum=bits[j]+bits[z],u=bits[i];
            if(!u)r+=22*k.pivot[2-i];
            Poly price=capSlack(t,caps[sum])*weight[u]/Q(sum==0?1:sum==1?3:9);
            Poly s=22*H.at({u,bits[j],bits[z]})+M[sum]+price;
            r+=s.tri(i,z,j);
        }
        return r;
    };
    Q largest=0;int patterns=0;
    for(int sum=0;sum<=3;++sum){
        Ind bits={int(sum==1||sum==3),int(sum>=2),int(sum>=2)};
        bool pure=sum==0||sum==3;
        Poly r=row(bits);
        need(r==sym2(r)&&(!pure||r==sym3(r)),"bit orbit symmetry");
        // Check every labelled row against its actual relabelling, even
        // though only four residual polynomials need box checks.
        for(int i=0;i<(pure?1:3);++i){
            Ind p{};for(int j=0;j<3;++j)p[(i+j)%3]=bits[j];
            need(row(p)==r.tri(i,(i+1)%3,(i+2)%3),"bit permutation");++patterns;
        }
        r+=T.slack(g,field(f.low,pure?"base":"mixed"),pure?to_string(sum)+"S3":"SL"+to_string(sum),pure);
        Q e=box3(r,f.cap,f.cap,rat(3,100000),"DIRECT-"+to_string(sum));
        largest=std::max(largest,e);
    }
    need(patterns==8,"bit count");return largest;
}
inline Mass directSigns(const Files& f,const Grams& gs,const Angular& k,const Q& fee){
    const Bank& g=gs.low;J low=f.low;
    items(field(low,"v"),0);
    auto a=qs(field(f.lower["whole"],"alpha"),10),m=qs(field(low,"r"),51);
    const Q L=qnum(field(low,"u")),gamma=g.get("count",1)(0,0);
    need(gamma>=0&&L>0,"count or objective sign");
    Q A=0,M=0;for(auto& q:a)A=std::max(A,q);
    for(auto& p:pricesAt(m,X[0]))M=std::max(M,Q(-floor1(-p,-1,1,16,15)));
    Q e1=singletonSign(g,a,L,gamma);
    Q e2=0;
    for(int i=0;i<2;++i)e2=std::max(e2,radialPair(g,k.k2,a,m,i));
    Q e3=directTriples(f,g,k,m);
    g.done();
    trace("DIRECT",L.get_d(),"errors",e1.get_d(),e2.get_d(),e3.get_d(),"allowance",gamma.get_d(),A.get_d(),M.get_d(),k.faceNorm.get_d());
    return {L,e1,e2,0,e3,0,fee,0,gamma,A,M,k.faceNorm};
}
} // namespace d4
