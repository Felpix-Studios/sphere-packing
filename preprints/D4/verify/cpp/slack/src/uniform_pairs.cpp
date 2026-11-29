#include <algorithm>
#include <array>

#include "order_stat.hpp"
#include "stage_model.hpp"

namespace d4s {
namespace typed = d4::typed;
namespace {
using Span = std::pair<Q,Q>;

Poly angular(const typed::PairTensor& tensor, const Q& first, const Q& second) {
    Poly coeff;
    for (int power=0; power<tensor.na; ++power)
        coeff.push_back(tensor.at(power,0,0) + first*tensor.at(power,1,0) + second*tensor.at(power,0,1) + first*second*tensor.at(power,1,1));
    return coeff;
}

Arb bounds(const Poly& poly, const Span& span) {
    auto coefficients = d4::os::poly_reparam_bernstein(poly, span.first, span.second);
    auto extremes = std::minmax_element(coefficients.begin(), coefficients.end());
    return interval(*extremes.first,*extremes.second);
}

bool nonpositive(const Poly& poly, const Span& span, const Arb& offset, unsigned depth, long& count) {
    if (++count>1024 || depth>45) return false;
    if (bounds(poly,span)+offset<=0) return true;
    Q mid=(span.first+span.second)/Q(2);
    return nonpositive(poly,{span.first,mid},offset,depth+1,count) && nonpositive(poly,{mid,span.second},offset,depth+1,count);
}

bool prove_patch(Model& model, const Key2& key, const Pt3& point, const Q& floor, const Q& width, std::array<Q,6>& patch) {
    const auto tensor=model.pair_tensor(key);
    const Span angles{point[0]-width,point[0]+width};
    const std::array<Span,2> radii{{{point[1],std::min(model.hi(key[0]),point[1]+width/Q(4))},
                                     {point[2],std::min(model.hi(key[1]),point[2]+width/Q(4))}}};
    std::array<Span,2> features;
    for (size_t axis=0; axis<2; ++axis)
        features[axis]={Q(-1),typed::tvar(model.lo(key[axis]),model.hi(key[axis]),radii[axis].second)};
    std::array<Arb,2> radial;
    for (size_t axis=0; axis<2; ++axis) {
        const int kind=key[axis];
        auto slope=[&](const Q& other){
            Poly coeff;
            for (int power=0; power<tensor.na; ++power)
                coeff.push_back((tensor.at(power,axis==0,axis==1)+other*tensor.at(power,1,1))*Q(2)/(model.hi(kind)-model.lo(kind)));
            return bounds(coeff,angles);
        };
        const Span& other=features[1-axis];
        radial[axis]=slope(other.first).union_(slope(other.second)) + exact::arb_fr(model.lam(kind)/Q(24))*
            cap_derivative(radii[axis].first).union_(cap_derivative(radii[axis].second));
    }
    if (key!=Key2{1,1}) {
        if (!(radial[0]<0 && radial[1]<0)) return false;
        Arb offset=exact::arb_fr(model.pair_old(key)+floor);
        for (const int kind:key) offset+=exact::arb_fr(model.lam(kind)/Q(24))*(exact::S_arb(model.lo(kind))-exact::S_arb(model.hi(kind)));
        long count=0;
        if (!nonpositive(angular(tensor,Q(-1),Q(-1)),angles,offset,0,count)) return false;
    } else {
        require_v(typed::tau(point[1],point[2])==point[0],"invalid uniform contact point");
        if (!(angles.first<point[0] && typed::tau(radii[0].second,radii[1].second)<angles.second)) return false;
        auto grad=d4::os::Pi_grad_bounds_arb(point[1],radii[0].second,point[2],radii[1].second,angles.first,angles.second);
        if (!grad) return false;
        auto deriv=[&](const Q& first,const Q& second){return bounds(derivative(angular(tensor,first,second)),angles);};
        Arb angular_slope=deriv(Q(-1),Q(-1));
        for (auto first:{features[0].first,features[0].second}) for(auto second:{features[1].first,features[1].second})
            angular_slope=angular_slope.union_(deriv(first,second));
        angular_slope-=(*grad)[3];
        if (!(angular_slope>0)) return false;
        auto major=tau_majorants(radii[0],radii[1]);
        if (!(radial[0]+(*grad)[1]+angular_slope*exact::arb_fr(major.first)<0 &&
              radial[1]+(*grad)[2]+angular_slope*exact::arb_fr(major.second)<0 && exact::arb_fr(floor)<pair_value(model,key,point))) return false;
    }
    patch={angles.first,angles.second,radii[0].first,radii[0].second,radii[1].first,radii[1].second};
    return true;
}
}

void verify_uniform_pair(Model& model, const Key2& key, const Pt3& point, const Q& floor) {
    require_v(model.q()==2 && model.M()==25 && point[1]==model.lo(key[0]) && point[2]==model.lo(key[1]) && floor>Q(0) &&
              pair_value(model,key,point)>exact::arb_fr(floor), "invalid uniform pair target or reference");
    std::array<Q,6> patch;
    bool ok=false;
    for (long denom:{1000,10000,100000}) if (prove_patch(model,key,point,floor,Q(1,denom),patch)) {ok=true;break;}
    require_v(ok,"uniform pair local closure failed: "+key_str(key));
    auto proof=typed::pair_check(model.ec(),model.L.AR,model.ks,model.q(),model.L.lam,model.M(),key,model.pair_old(key)+floor,450000,105,nullptr,&patch);
    require_v(proof.boxes==2*(proof.closed+proof.dropped)-1,"incomplete uniform pair cover");
}

static Q checked_increment(const Q& proved, const Q& fresh_paid, const Q& recorded_paid) {
    require_v(fresh_paid == recorded_paid, "previously spent pair floor differs from fresh result");
    require_v(proved >= fresh_paid, "new pair floor is below previously spent credit");
    return proved-fresh_paid;
}

void paid_floor_control() {
    require_v(checked_increment(Q(2,5),Q(1,5),Q(1,5))==Q(1,5) && checked_increment(Q(2,5),Q(2,5),Q(2,5))==Q(0),"incremental accounting control");
    bool smaller_rejected=false;
    try { checked_increment(Q(1,5),Q(2,5),Q(2,5)); } catch (const py::ValueError&) { smaller_rejected=true; }
    require_v(smaller_rejected,"new floor smaller than spent credit accepted");
    try { checked_increment(Q(2,5),Q(1,5),Q(0)); } catch (const py::ValueError&) { return; }
    throw py::ValueError("understated previously paid floor accepted");
}

Q incremental_credit(const Floors& floors, const Context& context) {
    auto model=load_model(22);
    require_v(context.typed.at(22).source==22 && floors.pair.size()==3 && floors.triple.size()==4,"incorrect uniform floor family");
    Q sum(0);
    const auto base=read_relocated(pjoin(context.old_dir,"families/G25w_a22.verified.json")).at("checks");
    for (const Key2& key:PAIRS) {
        const auto check=typed::pair_check(model->ec(),model->L.AR,model->ks,model->q(),model->L.lam,model->M(),key,model->pair_old(key));
        auto stats=js::Value::object();
        stats.set("boxes",jint(check.boxes)); stats.set("closed",jint(check.closed)); stats.set("grad_closed",jint(check.grad_closed));
        stats.set("dropped",jint(check.dropped)); stats.set("arb_calls",jint(check.arb_calls)); stats.set("worst_margin",js::Value::real(check.worst_margin));
        Q paid=saved_pair_floor(stats,true);
        Q recorded=saved_pair_floor(base.at(std::to_string(key[0])+","+std::to_string(key[1])),true);
        sum+=Q(typed::pair_count({22,3},key[0],key[1]))*checked_increment(floors.pair.at(key),paid,recorded);
    }
    for (const Key3& key:KEYS) sum+=Q(typed::triple_count({22,3},key[0],key[1],key[2]))*floors.triple.at(key);
    return sum;
}
}
