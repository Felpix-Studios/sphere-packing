#pragma once
#include "Data.hpp"
#include <flint/fmpz_mat.h>
namespace d4 {
struct ZMat {
    fmpz_mat_t a;
    explicit ZMat(int n){fmpz_mat_init(a,n,n);}
    ~ZMat(){fmpz_mat_clear(a);}
    ZMat(const ZMat&)=delete;
    fmpz* operator()(int i,int j){return fmpz_mat_entry(a,i,j);}
};
struct BMat {
    arb_mat_t a;
    explicit BMat(int n){arb_mat_init(a,n,n);}
    BMat(const BMat&)=delete;
    ~BMat(){arb_mat_clear(a);}
    arb_ptr operator()(int i,int j){return arb_mat_entry(a,i,j);}
};
struct Mat {
    int n;
    vector<Z> packed;
    const Z& at(int i,int j) const {
        if(j>i)std::swap(i,j);
        need(j>=0&&i<n,"Gram index");return packed[i*(i+1)/2+j];
    }
    Q operator()(int i,int j) const {return rat(at(i,j),unit192);}
};
// Given B with nonzero diagonal and zero upper triangle, exact strict diagonal
// dominance of B H B^t proves positive definiteness, whatever produced B.
inline void dominance(ZMat& H,ZMat& B,int n){
    for(int i=0;i<n;++i){
        need(!fmpz_is_zero(B(i,i)),"singular witness");
        for(int j=0;j<i;++j){
            need(fmpz_equal(H(i,j),H(j,i)),"asymmetric Gram");
            need(fmpz_is_zero(B(j,i)),"nontriangular witness");
        }
    }
    ZMat A(n),T(n),D(n);
    fmpz_mat_mul(A.a,B.a,H.a);
    fmpz_mat_transpose(T.a,B.a);
    fmpz_mat_mul(D.a,A.a,T.a);
    ZMat work(2);auto r=work(0,0),s=work(0,1);
    for(int i=0;i<n;++i){
        fmpz_set(r,D(i,i));
        for(int j=0;j<n;++j)if(i!=j){
            fmpz_abs(s,D(i,j));fmpz_sub(r,r,s);
        }
        need(fmpz_sgn(r)>0,"exact positive dominance");
    }
}
inline void positive(const Mat& M){
    const int n=M.n;
    need(n>0&&n<=400&&int(M.packed.size())==n*(n+1)/2,"triangular size");
    ZMat H(n),B(n);
    {
        BMat A(n),L(n),I(n),Y(n);
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            fmpz_set_mpz(H(i,j),M.at(i,j).get_mpz_t());
            arb_set_fmpz(A(i,j),H(i,j));arb_mul_2exp_si(A(i,j),A(i,j),-192);
        }
        need(arb_mat_cho(L.a,A.a,PREC)==1,"224-bit Gram Cholesky");
        arb_mat_one(I.a);arb_mat_solve_tril(Y.a,L.a,I.a,0,PREC);
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            need(arb_is_finite(Y(i,j)),"inverse witness");
            arb_mul_2exp_si(Y(i,j),Y(i,j),205);
            arf_get_fmpz(B(i,j),arb_midref(Y(i,j)),ARF_RND_NEAR);
        }
    }
    dominance(H,B,n);
}
struct Bank {
    map<string,Mat> all;
    mutable set<string> used;
    const Mat& get(const string& key,int n)const{
        auto it=all.find(key);need(it!=all.end()&&it->second.n==n,"Gram width or name "+key);
        used.insert(key);return it->second;
    }
    void done()const{need(used.size()==all.size(),"unused Gram");}
    void insert(const string& key,Mat&& m){
        positive(m);need(all.emplace(key,std::move(m)).second,"repeated Gram");
    }
    Bank(J object,int number){
        need(yyjson_is_obj(object)&&int(yyjson_obj_size(object))==number,"Gram count");
        size_t i,len;J k,v;
        yyjson_obj_foreach(object,i,len,k,v){
            int n=0;while(n<=400&&size_t(n*(n+1)/2)<yyjson_arr_size(v))++n;
            need(n>0&&n<=400,"Gram shape");Mat m{n,{}};
            for(J a:items(v,n*(n+1)/2))m.packed.push_back(znum(a));
            insert(str(k),std::move(m));
        }
    }
    Bank()=default;
};
struct Grams {
    Bank low,pairG,sos,ext;
    explicit Grams(const Files& f):low(field(f.low,"gram"),f.j==2?455:95),pairG(f.zt["grams"],60),sos(f.sos["grams"],58){
        if(f.j==1){
            Json ex(f.lo/"extras.json");shape(ex.root(),{"kind","rows"});
            need(str(ex["kind"])=="Q-singletons-1"&&yyjson_obj_size(ex["rows"])==14,"singleton shape");
            for(int g=1;g<=14;++g){
                string name="Z"+to_string(g)+"_0";
                Mat m=pairG.all.at(name);
                for(J a:items(field(ex["rows"],name),m.n+1))m.packed.push_back(znum(a));
                ++m.n;ext.insert(name,std::move(m));
            }
        }
        trace("POSITIVE",f.j,"Arb and exact integer congruences",low.all.size(),pairG.all.size(),sos.all.size(),ext.all.size());
    }
    void done()const{low.done();pairG.done();sos.done();ext.done();}
};
template<typename F> void rejected(F action,const string& cause){
    try{action();}catch(const std::runtime_error& e){
        need(string(e.what()).find(cause)!=string::npos,"wrong control failure "+string(e.what()));return;
    }
    throw std::runtime_error("accepted invalid input "+cause);
}
inline void gramControls(){
    rejected([](){Json d(string(R"({"m":[3,1,2],"m":[2]})"));},"duplicate");
    rejected([](){Json d(string(R"({"m":[2,1,2.1]})"));Bank b(d.root(),1);},"nonintegral");
    rejected([](){Json d(string(R"({"m":[2,1]})"));Bank b(d.root(),1);},"width");
    rejected([](){Json d(string(R"({"m":[2,true,2]})"));},"primitive");
    rejected([](){positive(Mat{2,{1,2,1}});},"Cholesky");
    rejected([](){positive(Mat{2,{1,1,1}});},"Cholesky");
    ZMat H(2),B(2);fmpz_mat_one(H.a);fmpz_mat_one(B.a);
    dominance(H,B,2);
    fmpz_set_si(B(1,0),2);
    rejected([&](){dominance(H,B,2);},"dominance");
    fmpz_one(B(0,1));rejected([&](){dominance(H,B,2);},"nontriangular");
    fmpz_zero(B(0,1));fmpz_zero(B(0,0));rejected([&](){dominance(H,B,2);},"singular");
    trace("PASS 9 Gram rejection controls");
}
} // namespace d4
