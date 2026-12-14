#pragma once
#include "Frames.hpp"
#include <string_view>
#include <numeric>
#include <bit>
namespace exact {
using namespace d4;
using std::string_view;
using std::ifstream;
using std::getline;

inline string row(std::istream& f){
    string r;need(bool(getline(f,r))&&!f.eof()&&!f.bad()&&r.size()<=20000000,"truncated or oversized line");
    return r;
}
inline std::pair<int,int> dimensions(const string& r){
    std::istringstream in(r);int a=integer(word(in,4),1,500),b=integer(word(in,4),1,500);
    end(in);return {a,b};
}
inline Z num(string_view s,bool allowNegative){
    size_t i=(!s.empty()&&allowNegative&&s.front()=='-')?1:0;
    need(s.size()>i&&s.size()<=17000&&s.find_first_not_of("0123456789",i)==string_view::npos,"integer");
    need(s[i]!='0'||(i==0&&s.size()==1),"leading or signed zero");
    return Z(string(s),10);
}
inline Q frac(string_view s,bool julia=true){
    auto pos=s.find('/');
    if(pos==string_view::npos)return Q(num(s,true));
    need(!julia||s.substr(pos,2)=="//","separator");
    Z a=num(s.substr(0,pos),true),b=num(s.substr(pos+(julia?2:1)),false);
    need(b>0,"denominator");
    Q q(a,b);q.canonicalize();
    // The archive is reduced. Exact comparison also protects the two triangle test.
    need(q.get_den()==b,"unreduced fraction");
    return q;
}
inline int bits(const Z& a){return int(mpz_sizeinbase(a.get_mpz_t(),2));}
inline bool divides(const Z& a,const Z& b){return mpz_divisible_p(b.get_mpz_t(),a.get_mpz_t());}
inline void extend(Z& den,const Z& d){
    if(!divides(d,den))mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),d.get_mpz_t());
    need(bits(den)<100000,"unexpected denominator");
}
inline Z quotient(const Z& a,const Z& b){
    need(b>0&&divides(b,a),"inexact division");
    Z x;mpz_divexact(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return x;
}
struct RMatrix {
    int m,n;
    vector<Q> entries;
    explicit RMatrix(std::istream& f){
        std::tie(m,n)=dimensions(row(f));entries.reserve(m*n);
        for(int i=0;i<m;++i){
            std::istringstream s(row(f));
            for(int j=0;j<n;++j)entries.emplace_back(frac(word(s,34002)));
            end(s);
        }
        need(f.peek()==std::istream::traits_type::eof()&&!f.bad(),"matrix trailer");
    }
    const Q& at(int i,int j)const{return entries.at(i*n+j);}
    void symmetric()const{
        need(m==n,"nonsquare dense");
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)need(at(i,j)==at(j,i),"asymmetric dense");
    }
    // Integral strict lower bounds in Loewner order at each Schur step.
    void positive(int scale=288)const{
        symmetric();
        vector<Z> a(n*n);
        auto entry=[&](int i,int j)->Z&{return a[i*n+j];};
        Z b,c;
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            const Q& q=at(i,j);b=q.get_num()<<scale;
            mpz_fdiv_q(entry(i,j).get_mpz_t(),b.get_mpz_t(),mpq_denref(q.get_mpq_t()));
            if(i==j)entry(i,j)-=n;
        }
        for(int k=0;k<n;++k){
            const Z& pivot=entry(k,k);need(pivot>0,"Schur pivot "+to_string(k));
            for(int i=k+1;i<n;++i){
                for(int j=k+1;j<=i;++j){
                    b=entry(i,k)*entry(j,k);
                    mpz_fdiv_q(c.get_mpz_t(),b.get_mpz_t(),pivot.get_mpz_t());
                    entry(i,j)-=c;
                }
                entry(i,i)-=n-k-1;
            }
        }
    }
};
inline RMatrix matrix(const fs::path& f){ifstream in(f);need(bool(in),"file "+f.string());return RMatrix(in);}
struct Block {
    int k,g,r;string name;
    fs::path poly(const fs::path& dir) const{return dir/("poly_"+to_string(k)+"_"+name+".txt");}
    fs::path dense(const fs::path& dir) const{return dir/("dense_"+name+".txt");}
    fs::path transform(const fs::path& dir) const{return dir/("transform_"+name+".txt");}
};
inline vector<Block> inventory(const fs::path& dir){
    ifstream f(dir/"metadata.txt");
    need(row(f)=="codebound"&&row(f)=="4 24 1//2 14 16 16"&&row(f)=="-1 -1//2 0 1//2","metadata");
    need(f.peek()==std::istream::traits_type::eof()&&!f.bad(),"metadata trailer");
    vector<Block> blocks;
    set<string> files={"metadata.txt","poly_1_sos1.txt"};
    auto put=[&](Block b,bool active=true){
        if(b.k)need(files.insert(b.poly(dir).filename().string()).second,"duplicate basis");
        if(!active)return;
        need(files.insert(b.dense(dir).filename().string()).second&&files.insert(b.transform(dir).filename().string()).second,"duplicate matrix");
        blocks.push_back(b);
    };
    for(int l=0;l<=14;++l)for(int m=0;m<=l&&l+m<=14;++m)
        if(l!=m||!(l%2))put({0,l,m,to_string(l)+"_"+to_string(m)});
    need(blocks.size()==60,"zonal count");
    for(int g=1;g<=2;++g)put({2,g,1,"sos2_"+to_string(g)});
    for(int g=1;g<=5;++g)for(int r=1;r<=3;++r)put({3,g,r,"sos3_"+to_string(g)+"_"+to_string(r)});
    for(int g=1;g<=12;++g)for(int r=1;r<=5;++r){
        if((g==8||g==12)&&r==1)continue;
        bool active=!(g>=6&&g<=7&&r==1)&&!(g==11&&r<=2)&&g<12;
        put({4,g,r,"sos4_"+to_string(g)+"_"+to_string(r)},active);
    }
    need(blocks.size()==127&&files.size()==331,"archive count");
    for(const auto& file:fs::directory_iterator(dir)){
        need(file.is_regular_file()&&!file.is_symlink()&&files.erase(file.path().filename().string())==1,"unexpected "+file.path().string());
    }
    need(files.empty(),"missing files");return blocks;
}
struct Term{unsigned key;Q q;};
using Sparse=vector<Term>;
struct Basis {
    int m,n;
    vector<Sparse> rows;
    const Sparse& weight(int a)const{return rows.at(a);}
    const Sparse& at(int a,int i)const{return rows.at(m+n*a+i);}
    explicit Basis(std::istream& f,int k){
        need(k>=2&&k<=4,"basis type");
        std::tie(m,n)=dimensions(row(f));need(m<=10,"number of copies");
        for(int p=0;p<m*(1+n);++p){
            Sparse terms;set<unsigned> used;
            while(true){
                if(f.peek()==std::istream::traits_type::eof()){
                    need(!f.bad()&&p+1==m*(1+n)&&!terms.empty(),"short basis input");break;
                }
                string r=row(f);if(r.empty())break;
                std::istringstream line(r);Q q=frac(word(line,100));Exp e{};
                for(int j=0;j<k*(k-1)/2;++j)e[j]=integer(word(line,3),0,16);
                end(line);
                need(sumdeg(e)<=(p<m?16:8)&&q!=0&&used.insert(pack(e)).second,"basis power or coefficient");
                terms.push_back({pack(e),q});
            }
            if(p<m)need(!terms.empty(),"empty weight");
            rows.emplace_back(std::move(terms));
        }
        need(f.peek()==std::istream::traits_type::eof()&&!f.bad(),"basis trailer");
    }
};
inline Basis basis(const fs::path& dir,const Block& b){
    ifstream in(b.poly(dir));need(bool(in),"basis file");return Basis(in,b.k);
}
template<typename F>inline void reject(F f,const string& where){
    try{f();}catch(const std::exception&){return;}
    throw std::runtime_error("bad control accepted "+where);
}
inline void controls(){
    for(string x:{"1.1","1/2","1//-3","1//0","2//4","+1","-0","3a","-","01","1///2","1//2x"})
        reject([&](){frac(x);},x);
    for(string x:{"2 2\n1 2\n2 1\n","2 2\n1 0\n1 1\n","1 1\n1","1 2\n1\n","1 1\n1\n1\n","1.0 1\n1\n","1 1\n0\n","1 1\n-1\n"})
        reject([&](){std::istringstream f(x);RMatrix(f).positive();},"dense");
    for(string x:{"1 1\n1 0\n\n1 1.5\n","1 1\n1 0\n\n1 1\n2 1\n","1 1\n1 1\n\n","1 1\n1 0\n\n1 1 1\n"})
        reject([&](){std::istringstream f(x);Basis(f,2);},"basis");
    std::istringstream a("2 2\n2 -1//3\n-1//3 2\n");RMatrix(a).positive();
    trace("PASS archive parser controls");
}
}
