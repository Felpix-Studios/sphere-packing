// A second, nonrecursive census and exact address check for the guarded
// five-centre run. No numerical library, search or other decoder headers.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
using namespace std;
using Nat=uint64_t;
using Big=__uint128_t;
using Int=int64_t;
using Word=string_view;
using Vec=array<int,10>;
constexpr Big addressExtent=Big(1)<<90;
constexpr int grid=512;
constexpr size_t expected=41959;
static void must(bool ok,const char *why) {if(!ok)throw runtime_error(why);}

struct Words {
    Word s;
    explicit Words(Word t):s(t){must(!s.empty()&&s.back()!=' '&&s.size()<=32768,"empty, padded or long line");}
    Word get(){
        auto k=s.find(' ');
        Word t=s.substr(0,k);
        must(!t.empty(),"missing token");
        s.remove_prefix(t.size()+(k!=Word::npos));
        return t;
    }
    unsigned number(unsigned high){
        Word t=get(); unsigned x=0;
        auto r=from_chars(t.begin(),t.end(),x);
        must(t.size()<=10 && (t.size()==1||t[0]!='0') && r.ec==errc{} && r.ptr==t.end() && x<=high,"bad integer");
        return x;
    }
    Word bits(size_t maxlen=90){
        auto v=get();
        if(v=="-")return {};
        must(v.size()<=maxlen&&v.find_first_not_of("01")==Word::npos,"bad path");
        return v;
    }
    void end()const{must(s.empty(),"trailing data");}
};
static Big first(Word path) {
    Big n=0;
    for(char c:path)n=n+n+unsigned(c-'0');
    return n<<(90-path.size());
}
struct Box{
    Vec l,h;
    bool outside()const{
        return *max_element(l.begin(),l.end())>h[0] || l[8]>h[7] || l[9]>h[8] ||
               l[4]+l[5]+l[6]>h[1]+h[2]+h[3];
    }
};
struct Task{
    Vec corner{};
    string prefix;
    explicit Task(Words& w){
        for(int& x:corner){x=int(w.number(7));must(x>=4,"edge range");}
        prefix=w.bits();w.end();
    }
    Box at(Word suffix)const{
        // Each successive round takes one additional bit in every edge.
        Box b{};
        for(size_t j=0;j<10;j++) {
            int n=corner[j],w=grid;
            for(size_t bit=j;bit<prefix.size()+suffix.size();bit+=10){
                auto ch=bit<prefix.size()?prefix[bit]:suffix[bit-prefix.size()];
                n=2*n+(ch-'0'); w/=2;
            }
            must(w>0,"grid exhausted");
            b.l[j]=n*w;b.h[j]=(n+1)*w;
        }
        return b;
    }
};
// Bareiss elimination on 512 E. A nonpositive leading minor rejects PD.
// Minors fit int64 by 120*2048^5. Compute products and differences in int128.
static Int pivot(Vec lo){
    Int a[5][5]{};int m=0;
    for(int i=0;i<5;i++){
        a[i][i]=4*grid;
        for(int j=i+1;j<5;j++)a[i][j]=a[j][i]=4*grid-lo[m++];
    }
    Int last=1;
    for(int k=0;k<4;k++){
        Int p=a[k][k]; if(p<=0)return p;
        for(int j=k+1;j<5;j++)for(int i=j;i<5;i++){
            __int128 num=__int128(a[i][j])*p-__int128(a[i][k])*a[j][k];
            __int128 q=num/last;
            must(q*last==num&&q<=numeric_limits<Int>::max()&&q>=numeric_limits<Int>::min(),"Schur minor");
            a[i][j]=Int(q);
        }
        last=p;
    }
    return a[4][4];
}
static bool large_triangle(Vec p){
    int d[5][5]={},m=0;
    for(int i=0;i<5;i++)for(int j=0;j<i;j++){
        // Map pairs to lexicographic edge indices 01,02,...,34.
        m=j*(9-j)/2+i-j-1;
        d[j][i]=p[m];
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++){
        int a=d[i][j],b=d[i][k],c=d[j][k];
        int den=4*a*b-(a+b-c)*(a+b-c);
        must(den>0,"triangle");
        if(a*b*c>2*den)return true;
    }
    return false;
}
static vector<Vec> root_file(const char *file){
    ifstream f(file,ios::binary);
    string h=string("\x93NUMPY\x01\0\x76\0",10)+"{'descr': '<f8', 'fortran_order': False, 'shape': (41959, 2, 10), }";
    h.resize(127,' ');h+='\n';
    string r(128,'\0');
    must(f.read(r.data(),128)&&r==h,"unexpected NPY schema");
    vector<Vec> roots(expected);
    for(auto& c:roots)for(int top=0;top<2;top++)for(int& x:c){
        unsigned char bytes[8]={};
        must(bool(f.read(reinterpret_cast<char*>(bytes),8)),"short NPY payload");
        Nat v=0;
        for(int j=7;j>=0;j--)v=256*v+bytes[j];
        constexpr Nat minbits=0x4010000000000000ull, delta=Nat(1)<<50;
        must(v>=minbits&&v<=minbits+4*delta&&(v-minbits)%delta==0,"noninteger NPY endpoint");
        int d=4+int((v-minbits)/delta);
        if(top)must(d==x+1,"root width");
        else {must(d!=8,"root origin");x=d;}
    }
    must(f.peek()==EOF&&!f.bad(),"long NPY payload");return roots;
}
static void census(const char *file,const char *rows){
    auto roots=root_file(file);
    set<Vec> left(roots.begin(),roots.end());
    must(left.size()==expected,"repeated root");
    size_t out=0,sym=0,kept=0;
    for(unsigned rank=0;rank<(1u<<20);rank++){
        Vec x{};Box u{};
        for(int j=0;j<10;j++){
            x[j]=4+int((rank>>(2*j))&3u);
            u.l[j]=grid*x[j];u.h[j]=u.l[j]+grid;
        }
        if(u.outside()) ++sym;
        else if(large_triangle(x)){
            must(pivot(u.l)<=0,"triangle prune lacks Gram failure");
            ++out;
        }else{must(left.erase(x)==1,"missing root");++kept;}
    }
    must(left.empty()&&sym==739263&&out==267354&&kept==expected,"grid totals");
    vector<vector<string>> paths(expected);
    ifstream f(rows);
    size_t count=0;
    for(string s;getline(f,s);){
        must(!f.eof()&&++count<=42952,"missing newline or extra assignment");
        Words w(s);
        unsigned idx=w.number(expected-1);
        Task t(w);
        must(roots[idx]==t.corner&&t.prefix.size()<=8,"assignment root");
        paths[idx].push_back(t.prefix);
    }
    must(f.eof()&&!f.bad()&&count==42952,"missing assignments");
    map<size_t,size_t> pattern;
    for(auto& p:paths){
        ++pattern[p.size()];sort(p.begin(),p.end()); Big cursor=0;
        for(auto& bits:p){
            must(first(bits)==cursor,"duplicate or missing root prefix");
            cursor+=addressExtent>>bits.size();
        }
        must(cursor==addressExtent,"uncovered root suffix");
    }
    must(pattern==map<size_t,size_t>{{1,41948},{4,1},{8,1},{32,3},{64,2},{128,2},{256,2}},"root prefix pattern");
    cout<<"CENSUS PASSED grid 1048576 sym "<<sym<<" out "<<out<<" roots "<<kept<<" tasks "<<count<<'\n';
}

// Exact positive normalized binary64 endpoints. For fixed exponent compare
// the hexadecimal digit strings lexicographically. A proper extension of
// a prefix has a nonzero final digit and hence strictly greater value.
struct End {
    int exponent;
    Word digits,raw;
    explicit End(Word v):exponent(0),raw(v){
        must(v.starts_with("0x1"),"slab leading digit");
        v.remove_prefix(3);auto p=v.find('p');
        must(p!=Word::npos,"slab exponent missing");
        if(p){
            must(p>=2&&p<=14&&v[0]=='.'&&v[p-1]!='0',"slab fraction");
            digits=v.substr(1,p-1);
            must(digits.find_first_not_of("0123456789abcdef")==Word::npos,"hex digit");
        }
        v.remove_prefix(p+1);
        must(v.size()>=2&&v.size()<=4&&(v[0]=='+'||v[0]=='-'),"exponent sign");
        for(size_t i=1;i<v.size();i++){
            must('0'<=v[i]&&v[i]<='9',"exponent decimal");
            exponent=10*exponent+v[i]-'0';
        }
        must((v.size()==2||v[1]!='0')&&(exponent||v[0]=='+'),"noncanonical exponent");
        if(v[0]=='-')exponent=-exponent;
        must(exponent>=-100 && (exponent<20 || (exponent==20&&digits.empty())),"slab scale");
    }
    bool operator<(const End& b) const{
        return exponent==b.exponent ? digits<b.digits : exponent<b.exponent;
    }
};
using Slab=pair<End,End>;
struct Cut {
    Big end;vector<Slab> slabs;
};
struct Totals{
    Nat count[128]={},calls=0,marked=0,gaps=0,n=0,depth=0,lanes=0;
};
static vector<Slab> pay(Words& w,Totals& t,bool split){
    vector<Slab> v; unsigned calls=w.number(64);
    must(calls||!split,"missing split calls");t.calls+=calls;
    while(calls--){
        unsigned n=w.number(4);must(n,"no lanes");
        unsigned mask=w.number((1u<<n)-1);
        must(mask,"missing mask");++t.count[0]; t.lanes+=n;
        for(unsigned i=0;i<n;i++){
            End a(w.get());End b(w.get());must(a<b,"slab order");
            if(mask>>i&1u){v.emplace_back(a,b);++t.marked;}
        }
    }
    return v;
}
static void residual(Words& w,Totals& t,vector<Slab>& v,const vector<Cut>& cuts){
    for(auto& x:cuts)v.insert(v.end(),x.slabs.begin(),x.slabs.end());
    sort(v.begin(),v.end(),[](auto& a,auto& b){return a.first<b.first;});
    must(w.get()=="rest","missing residual");
    unsigned n=w.number(1+unsigned(v.size())),seen=0;
    Word prev="0x0p+0";
    for(size_t i=0;i<v.size();){
        size_t j=i+1;End right=v[i].second;
        for(;j<v.size()&&!(right<v[j].first);j++)
            if(right<v[j].second)right=v[j].second;
        must(w.get()==(seen?"1":"0")&&w.get()==prev&&w.get()==v[i].first.raw&&w.get()=="1","gap mismatch");
        ++seen;prev=right.raw;i=j;
    }
    must(w.get()==(seen?"1":"0")&&w.get()==prev&&w.get()=="inf"&&w.get()=="0","final residual");
    must(++seen==n,"gap count");t.gaps+=seen;
}
struct Record{
    unsigned task;
    Word path,body;
    bool operator<(const Record& b)const{
        return task==b.task ? path<b.path : task<b.task;
    }
};
static string load(const char* path){
    ifstream f(path,ios::binary|ios::ate);
    auto n=f.tellg();must(n>0 && n<=streampos(1ll<<30),"records size");
    string s(size_t(n),'\0');f.seekg(0);
    must(f.read(s.data(),n)&&f.peek()==EOF&&!f.bad()&&s.back()=='\n',"records read");
    return s;
}
struct Hard {
    Int value=numeric_limits<Int>::max();
    string line;
    void update(Int score,const Record& e,Word tag,const char *metric,const Task& t,const Box& b){
        if(score>=value)return;
        value=score;
        line="CAND "+string(tag)+" "+metric+" "+to_string(score)+" "+to_string(e.task)+" "+t.prefix+string(e.path);
        if(t.prefix.empty()&&e.path.empty())line+='-';
        for(auto x:b.l)line+=" "+to_string(x);
        for(auto x:b.h)line+=" "+to_string(x);
    }
};
static void unit(const char* file,const char* records,const char* walk){
    vector<Task> tasks;
    ifstream in(file);
    set<pair<Vec,string>> keys;
    for(string s;getline(in,s);){
        must(!in.eof()&&tasks.size()<expected,"task count or newline");
        Words w(s);Task u(w);
        tasks.push_back(u);
        must(keys.emplace(u.corner,u.prefix).second,"duplicate task");
    }
    must(in.eof()&&!in.bad()&&!tasks.empty(),"tasks input");
    for(auto i=next(keys.begin());i!=keys.end();i++){
        auto j=prev(i);
        must(i->first!=j->first||!i->second.starts_with(j->second),"nested task");
    }
    const string raw=load(records);
    vector<Record> v;v.reserve(count(raw.begin(),raw.end(),'\n'));
    Word rows=raw;
    while(!rows.empty()){
        size_t n=rows.find('\n');
        must(n<=16384&&v.size()<30000000,"records size bound");
        Words w(rows.substr(0,n));rows.remove_prefix(n+1);
        unsigned j=w.number(unsigned(tasks.size()-1));
        Word path=w.bits(90-tasks[j].prefix.size());
        v.push_back({j,path,w.s});
    }
    sort(v.begin(),v.end());
    Totals t;
    ifstream check(walk);
    vector<Cut> cuts;
    map<char,array<Hard,2>> best;
    Big cursor=0;size_t id=0;
    string row;
    for(auto& e:v){
        if(t.n)must(v[t.n-1]<e,"duplicate key");
        ++t.n;
        if(e.task!=id){
            must(cursor==addressExtent&&e.task==id+1,"skipped or uncovered task");
            id++;cursor=0;cuts.clear();
        }
        must(first(e.path)==cursor,"overlap or hole");
        while(!cuts.empty()&&cuts.back().end<=cursor)cuts.pop_back();
        Big end=cursor+(addressExtent>>e.path.size());
        must(end<=addressExtent&&(cuts.empty()||end<=cuts.back().end),"illegal nesting");
        auto& task=tasks.at(id);
        size_t depth=e.path.size()+task.prefix.size();
        t.depth=max(t.depth,Nat(depth));
        Box b=task.at(e.path);
        Words r(e.body);
        Word k=r.get();
        must(k.size()==1&&Word("012456SP").find(k)!=Word::npos,"kind outside production");
        char tag=k[0];t.count[unsigned(tag)]++;
        must(getline(check,row)&&!check.eof(),"missing or truncated walk row");
        Words w(row);
        must(w.number(unsigned(tasks.size()-1))==e.task&&w.bits()==e.path&&w.get()==k,"walk key or kind");
        for(int i=0;i<10;i++){
            must(w.number(8u<<20)==unsigned(b.l[i])<<11 && w.number(8u<<20)==unsigned(b.h[i])<<11,"walk endpoints");
        }
        if(tag=='0')must(b.outside(),"non-strict symmetry exclusion");
        else{
            Int d=pivot(b.l);
            bool vacuous=(tag=='6'||tag=='1');
            must((d<=0)==vacuous,"outside decision differs from exact lower corner");
            if(Word("12456").find(tag)!=Word::npos){
                auto& hard=best[tag];
                hard[0].update(vacuous?-d:d,e,k,"pivot",task,b);
                hard[1].update(Int(90-depth),e,k,"depth",task,b);
            }
        }
        if(tag=='S'||tag=='P'){
            r.number(9);
            if(tag=='S')must(depth<90&&r.number(9)==depth%10,"unexpected split axis");
            auto lanes=pay(r,t,tag=='S');
            if(tag=='P')residual(w,t,lanes,cuts);
            else cuts.push_back({end,std::move(lanes)});
        }
        w.end();r.end();
        if(tag!='S')cursor=end;
    }
    must(id+1==tasks.size()&&cursor==addressExtent,"last suffix missing");
    must(check.peek()==EOF&&!check.bad(),"extra walk data");
    Nat leaves=t.n-t.count['S'];
    must(leaves>=tasks.size()+t.count['S']&&t.calls==t.count[0],"split counts");
    for(auto& [_,group]:best)for(auto& m:group)cout<<m.line<<'\n';
    cout<<"MASS PASSED tasks "<<tasks.size()<<" records "<<t.n;
    for(unsigned char ch:Word("012456XSP"))cout<<' '<<ch<<' '<<t.count[ch];
    cout<<" implicit "<<(leaves-tasks.size()-t.count['S'])<<" calls "<<t.calls
        <<" marked "<<t.marked<<" gaps "<<t.gaps<<" lanes "<<t.lanes<<" depth "<<t.depth<<'\n';
}
int main(int argc,char** argv){
    try{
        if(argc==4&&Word(argv[1])=="census")census(argv[2],argv[3]);
        else if(argc==5&&Word(argv[1])=="unit")unit(argv[2],argv[3],argv[4]);
        else throw runtime_error("expected census NPY LIST or unit TASKS RECORDS WALK");
        cout.flush();must(bool(cout),"output");
    }catch(const exception& e){cerr<<"MASS FAILED "<<e.what()<<'\n';return 2;}
}
