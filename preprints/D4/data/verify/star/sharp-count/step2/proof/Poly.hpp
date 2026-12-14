#pragma once
#include "Positive.hpp"
#include <flint/fmpq_mpoly.h>
#include <unordered_map>
#include <bit>
namespace d4 {
// One context, six indeterminates. A triple uses the first three.
using Exp=array<ulong,6>;
using Perm=array<slong,6>;
using IntTerms=std::unordered_map<unsigned,Z>;
inline int sumdeg(const Exp& a){return int(std::accumulate(a.begin(),a.end(),0UL));}
inline unsigned pack(const Exp& e){
    unsigned result=0;for(int i=5;i>=0;--i){
        if(e[i]>=32)throw std::runtime_error("unpackable degree");
        result=(result<<5)+unsigned(e[i]);
    }
    return result;
}
inline Exp unpack(unsigned a){Exp x;for(auto& k:x){k=a&31U;a>>=5;}return x;}
struct Context {
    fmpq_mpoly_ctx_t c;
    Context(){fmpq_mpoly_ctx_init(c,6,ORD_LEX);}
    ~Context(){fmpq_mpoly_ctx_clear(c);}
};
inline Context Ctx;
inline auto C=Ctx.c;
struct FQ{
    fmpq_t x;
    FQ(){fmpq_init(x);}
    explicit FQ(const Q& v):FQ(){fmpq_set_mpq(x,v.get_mpq_t());}
    ~FQ(){fmpq_clear(x);}
    FQ(const FQ&)=delete;
    Q get()const{Q v;fmpq_get_mpq(v.get_mpq_t(),x);return v;}
};
struct FZ{
    fmpz_t x;
    FZ(){fmpz_init(x);}
    ~FZ(){fmpz_clear(x);}
    FZ(const FZ&)=delete;
    Z get()const{Z v;fmpz_get_mpz(v.get_mpz_t(),x);return v;}
};
inline Q rationalPower(Q b,int k){
    need(k>=0,"negative power");Q r=1;
    for(;k;k>>=1){if(k&1)r*=b;b*=b;}return r;
}
struct Poly {
    fmpq_mpoly_t x;
    Poly(){fmpq_mpoly_init(x,C);}
    Poly(const Poly& b):Poly(){fmpq_mpoly_set(x,b.x,C);}
    Poly(Poly&& b)noexcept:Poly(){fmpq_mpoly_swap(x,b.x,C);}
    Poly(long b):Poly(){fmpq_mpoly_set_si(x,b,C);}
    template<class T,class U> Poly(const __gmp_expr<T,U>& b):Poly(){
        FQ v{Q(b)};fmpq_mpoly_set_fmpq(x,v.x,C);
    }
    ~Poly(){fmpq_mpoly_clear(x,C);}
    Poly& operator=(Poly b){fmpq_mpoly_swap(x,b.x,C);return *this;}
    static Poly variable(int n){
        need(n>=0&&n<6,"generator");Poly z;fmpq_mpoly_gen(z.x,n,C);return z;
    }
    int size()const{return int(fmpq_mpoly_length(x,C));}
    int degree()const{return int(fmpq_mpoly_total_degree_si(x,C));}
    int degree(int i)const{return int(fmpq_mpoly_degree_si(x,i,C));}
    void check(int maxD,int dim)const{
        need(fmpq_mpoly_is_canonical(x,C)&&degree()<=maxD,"degree or polynomial form");
        for(int i=dim;i<6;++i)need(degree(i)<=0,"extra polynomial variable");
    }
    friend Poly operator+(const Poly& a,const Poly& b){Poly z;fmpq_mpoly_add(z.x,a.x,b.x,C);return z;}
    friend Poly operator-(const Poly& a,const Poly& b){Poly z;fmpq_mpoly_sub(z.x,a.x,b.x,C);return z;}
    friend Poly operator-(const Poly& a){Poly z;fmpq_mpoly_neg(z.x,a.x,C);return z;}
    friend Poly operator*(const Poly& a,const Poly& b){Poly z;fmpq_mpoly_mul(z.x,a.x,b.x,C);return z;}
    friend Poly operator/(const Poly& a,const Q& b){
        need(b!=0,"divisor");FQ v(b);Poly z;fmpq_mpoly_scalar_div_fmpq(z.x,a.x,v.x,C);return z;
    }
    friend bool operator==(const Poly& a,const Poly& b){return fmpq_mpoly_equal(a.x,b.x,C);}
    Poly power(int n)const{
        Poly z;need(n>=0&&fmpq_mpoly_pow_ui(z.x,x,n,C),"raising power");return z;
    }
    Poly& operator+=(const Poly& b){fmpq_mpoly_add(x,x,b.x,C);return *this;}
    Poly& operator-=(const Poly& b){fmpq_mpoly_sub(x,x,b.x,C);return *this;}
    Poly& operator*=(const Poly& b){fmpq_mpoly_mul(x,x,b.x,C);return *this;}
    Poly mul(const Q& b)const{
        FQ v(b);Poly z;fmpq_mpoly_scalar_mul_fmpq(z.x,x,v.x,C);return z;
    }
    Poly sub(array<Poly,6> s)const{
        array<fmpq_mpoly_struct*,6> p;
        for(int i=0;i<6;++i)p[i]=s[i].x;
        Poly z;need(fmpq_mpoly_compose_fmpq_mpoly(z.x,x,p.data(),C,C),"composition");return z;
    }
    Poly relabel(Perm s)const{
        for(int i:s)need(0<=i&&i<6,"variable permutation");
        Poly z;fmpq_mpoly_compose_fmpq_mpoly_gen(z.x,x,s.data(),C,C);return z;
    }
    Poly tri(int i,int j,int k)const{return relabel({i,j,k,3,4,5});}
    Q value(array<Q,6> s)const{
        array<FQ,6> z;array<fmpq*,6> values;
        for(int i=0;i<6;++i){fmpq_set_mpq(z[i].x,s[i].get_mpq_t());values[i]=z[i].x;}
        FQ r;need(fmpq_mpoly_evaluate_all_fmpq(r.x,x,values.data(),C),"evaluation");return r.get();
    }
    template<class F> void terms(F add)const{
        FQ z;Exp e;
        for(int i=0;i<size();++i){
            fmpq_mpoly_get_term_exp_ui(e.data(),x,i,C);
            fmpq_mpoly_get_term_coeff_fmpq(z.x,x,i,C);add(e,z.get());
        }
    }
    // c times an integral polynomial, without per-term rational conversions.
    Q content()const{Q q;fmpq_get_mpq(q.get_mpq_t(),x->content);return q;}
    template<class F> void integers(F add)const{
        Exp e;
        for(int i=0;i<size();++i){
            fmpq_mpoly_get_term_exp_ui(e.data(),x,i,C);
            Z z;fmpz_get_mpz(z.get_mpz_t(),x->zpoly->coeffs+i);add(e,z);
        }
    }
    void push(const Exp& e,const Z& q){
        FZ z;fmpz_set_mpz(z.x,q.get_mpz_t());fmpz_mpoly_push_term_fmpz_ui(x->zpoly,z.x,e.data(),C->zctx);
    }
    void finish(const Q& scale){
        fmpq_set_mpq(x->content,scale.get_mpq_t());
        fmpq_mpoly_sort_terms(x,C);fmpq_mpoly_combine_like_terms(x,C);
        need(fmpq_mpoly_is_canonical(x,C),"noncanonical construction");
    }
    static Poly from(const IntTerms& a,const Q& scale=1){
        Poly p;for(const auto& [e,v]:a)if(v!=0)p.push(unpack(e),v);
        p.finish(scale);return p;
    }
};
inline const array<Poly,6> X={Poly::variable(0),Poly::variable(1),Poly::variable(2),
                              Poly::variable(3),Poly::variable(4),Poly::variable(5)};
using Polys=vector<Poly>;
inline Polys powers(const Poly& a,int n){
    Polys s{1};for(int i=0;i<n;++i)s.push_back(s.back()*a);return s;
}
inline Polys recursion(const Poly& a,int n,char kind){
    need(n>=0&&(kind=='T'||kind=='U'||kind=='P'),"recurrence");
    Polys s{1};if(n==0)return s;s.push_back(a*(kind=='U'?2:1));
    for(int i=1;i<n;++i)
        s.push_back(kind=='P'?((2*i+1)*a*s[i]-i*s[i-1])/(i+1):2*a*s[i]-s[i-1]);
    return s;
}
inline Poly mapToUnit(const Poly& x,const Q& l,const Q& h){
    need(l<h,"angular interval");return (2*x-(l+h))/Q(h-l);
}
inline Poly Tsum(const vector<Q>& v,const Poly& t){
    need(!v.empty(),"empty sum");Poly o=0;
    auto h=recursion(t,int(v.size())-1,'T');
    for(size_t i=0;i<v.size();++i)o+=h[i].mul(v[i]);return o;
}
inline Poly sym3(const Poly& f){
    return (f+f.tri(0,2,1)+f.tri(1,0,2)+f.tri(1,2,0)+f.tri(2,0,1)+f.tri(2,1,0))/6;
}
inline Poly sym2(const Poly& f){return (f+f.tri(0,2,1))/2;}
inline Poly dot(const Mat& h,const Polys& a,const Polys& b,int i0=0,int j0=0){
    need(i0>=0&&j0>=0&&int(a.size())+i0<=h.n&&int(b.size())+j0<=h.n,"Gram dimension");
    Poly v;
    for(int i=0;i<int(a.size());++i){
        Poly t;
        for(int j=0;j<int(b.size());++j)t+=b[j].mul(h.at(i0+i,j0+j));
        v+=t*a[i];
    }
    return v/unit192;
}
inline Poly quad(const Mat& h,const Polys& a){
    need(h.n==int(a.size()),"Gram quadratic width");
    Poly v;
    for(int i=0;i<h.n;++i){
        Poly t=a[i].mul(h.at(i,i));
        for(int j=0;j<i;++j)t+=a[j].mul(2*h.at(i,j));
        v+=t*a[i];
    }
    return v/unit192;
}
inline int edge(int i,int j){
    need(i!=j&&i>=0&&j>=0&&i<4&&j<4,"edge");
    if(i>j)std::swap(i,j);return i*3-i*(i+1)/2+j-1;
}
inline vector<Perm> permutations(){
    vector<Perm> all;array<int,4> a={0,1,2,3};
    do{
        Perm t{};int n=0;
        for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)t[n++]=edge(a[i],a[j]);
        all.push_back(t);
    }while(std::next_permutation(a.begin(),a.end()));
    need(set<Perm>(all.begin(),all.end()).size()==24,"S4 actions");return all;
}
inline const auto actions=permutations();
inline Poly sym4(const Poly& t){
    Poly s;for(auto p:actions)s+=t.relabel(p);return s/24;
}
} // namespace d4
