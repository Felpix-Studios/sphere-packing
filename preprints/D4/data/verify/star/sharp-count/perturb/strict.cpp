// Consume dense exact rational tensor coefficients from charge.py, not a floating model.
#include "kernel/bern3.hpp"
#include <iostream>
#include <stdexcept>
#include <algorithm>
#include <string>
using namespace std;
using namespace bern3;
void require(bool b,const string& e){if(!b)throw runtime_error(e);}
int integer(int lo,int hi){
    string s; require(bool(cin>>s) && s.size()<10 && s.find_first_not_of("0123456789")==string::npos,"integer");
    int v=stoi(s);require(lo<=v && v<=hi,"range");return v;
}
struct Rat{
    fmpq_t v;
    Rat(){fmpq_init(v);}
    Rat(const Rat& b){fmpq_init(v);fmpq_set(v,b.v);}
    ~Rat(){fmpq_clear(v);}
};
Rat readq(){
    string s;require(bool(cin>>s)&&s.size()<=4096,"rational length");
    auto k=s.find('/');
    require(!s.empty() && s[0]!='/' && k!=s.size()-1 && count(s.begin(),s.end(),'/')<=1 &&
        s.find_first_not_of("0123456789/",s[0]=='-')==string::npos,"rational");
    Rat q;require(fmpq_set_str(q.v,s.c_str(),10)==0 && fmpz_sgn(fmpq_denref(q.v))>0,"rational syntax");
    fmpq_canonicalise(q.v);return q;
}
int main(int argc,char**argv){
    try{
        if(argc==2 && string(argv[1])=="--help"){cout<<"strict < exact_tensor_stream\n";return 0;}
        require(argc==1,"arguments");
        const int threads=integer(1,8),n=integer(3,33),num=integer(1,32);
        long nodes=0,closed=0;
        for(int no=0;no<num;no++){
            Problem p;
            p.kind=Kind::Triple;p.mode=Mode::Strict;
            p.use_double=false;p.double_decides=false;p.use_filter=false;p.max_depth=78;
            for(int i=0;i<3;i++){
                auto x=readq(),y=readq();
                require(fmpq_cmp(x.v,y.v)<0 && fmpq_cmp_si(x.v,-1)>=0 && fmpq_cmp_si(y.v,1)<=0,"endpoint");
                p.lo[i]=Real::rational(x.v);p.hi[i]=Real::rational(y.v);
            }
            p.Tmono=ArbTensor(n,n,n);p.Gmono=triple_gram_G();
            for(size_t i=0;i<p.Tmono.size();i++)arb_set_fmpq(p.Tmono.a+i,readq().v,PREC);
            cout<<"root "<<no<<flush;
            auto r=run(p,threads);
            cout<<" nodes="<<r.nodes<<" cert="<<r.certified<<" pruned="<<r.pruned<<" depth="<<r.deepest<<" arb="<<r.closed_arb<<" double="<<r.closed_double<<endl;
            require(r.ok&&r.error.empty()&&r.closed_double==0&&r.open.empty()&&r.nodes==2*(r.certified+r.pruned)-1&&r.closed_arb>=r.certified,"tree "+r.error);
            nodes+=r.nodes;closed+=r.certified;
        }
        string tail;require(!(cin>>tail)&&cin.eof()&&closed>0,"end");
        cout<<"PASS_ARB "<<num<<" "<<nodes<<" "<<closed<<" "<<PREC<<endl;
        return 0;
    }catch(exception& e){cerr<<"FAIL "<<e.what()<<endl;return 1;}
}
