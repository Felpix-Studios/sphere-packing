#pragma once
#include "Final.hpp"
namespace d4 {
using Partition=vector<array<int,3>>;
constexpr int mesh=8000000, first=16640000, last=21760000, split=16800000;
inline Partition grid(std::istream& in){
    auto get=[&](){return integer(word(in,10),0,last);};
    need(word(in,40)=="D4-STRICT-v1"&&get()==mesh,"mesh or signature");
    int n=get(),cur=first;
    need(n==2560,"group count");
    Partition a;
    for(int i=0;i<n;++i){
        int l=get(),h=get(),step=get();
        need(l==cur&&h-l==2000&&step==1&&h<=last,"gap, overlap or stride");
        a.push_back({l,h,step});cur=h;
    }
    need(cur==last,"outer endpoint");end(in);return a;
}
inline void cells(const Partition& partition){
    static_assert(25*first==52*mesh&&25*last==68*mesh&&10*split==21*mesh);
    static_assert(last-first==5120000);
    const Ball eps=val(1,1000000),half=eps/2,R=root(8,2),den=cube(R-2);
    need(3/(R-2)<4&&3/(R-2)/mesh<half,"derivative");
    // w(h) is the smallest admissible pole weight. Include both endpoints.
    Ball hi,delta,z,weight,price,target,ceiling,threshold,prev,minGain=1;
    auto compute=[&](int i,Ball& w){
        arb_set_si(hi.x,i);arb_div_ui(hi.x,hi.x,mesh,PREC);
        arb_sub(delta.x,R.x,hi.x,PREC);
        arb_sqr(z.x,delta.x,PREC);arb_mul(z.x,z.x,delta.x,PREC);
        arb_div(w.x,z.x,den.x,PREC);
    };
    compute(first,prev);
    need(0<prev&&prev<1,"left weight");
    const Ball start=24-prev,base=24-eps,top=24;
    need(val(232626297,10000000)<start&&start<val(232626298,10000000),"bottom target");
    int cur=first,total=0,bottom=0,ties=0;
    for(auto [lo,high,step]:partition){
        need(lo==cur&&step==1&&high>lo,"cell adjacency");
        for(int left=lo;left<high;left+=step){
            int right=left+step;
            compute(right,weight);
            arb_sub(target.x,top.x,prev.x,PREC);
            arb_sub(ceiling.x,base.x,weight.x,PREC);
            arb_sub(price.x,target.x,ceiling.x,PREC);
            need(arb_is_positive(weight.x)&&weight<prev&&half<price,"strict cell target");
            arb_min(minGain.x,minGain.x,price.x,PREC);
            if(left==first)cout<<"BOTTOM T="<<target<<" complement ceiling="<<ceiling<<"\n";
            bottom+=int(right<=split);ties+=int(left!=first);++total;
            arb_swap(prev.x,weight.x);cur=right;
        }
    }
    need(cur==last&&total==5120000&&bottom==160000&&ties==total-1,"partition count");
    need(half<minGain&&prev<val(9,4000),"outer margin");
    // Evaluate the terminal closed-cell target again with the direct formula.
    // T(l) and w(h) use no indicator. Monotonicity holds across either endpoint.
    auto w=[&](const Ball& r){return cube((R-r)/(R-2));};
    const Ball rim=val(68,25),step=val(1,mesh);
    const Ball left=w(rim-step),at=w(rim),right=w(rim+step);
    need(0<right&&right<at&&at<left&&left<val(9,4000),"rim monotonicity");
    need(arb_overlaps(prev.x,at.x)&&half<(top-left)-(base-at),"rim endpoint");
    need(half<(top-at)-(base-right),"rim right limit");
    cout<<"PASS_STRICT_CELLS precision=224 cells="<<total<<" shared="<<ties<<" bottom="<<bottom
        <<" start=52/25 end=68/25 rim_jump=0 min_gain="<<minGain<<"\n";
}
} // namespace d4
