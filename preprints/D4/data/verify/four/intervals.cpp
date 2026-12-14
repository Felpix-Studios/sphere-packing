// A second, nonrecursive checker of the fresh visit records.
// No production headers, numpy, tree parser or historical tasks are imported.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <sqlite3.h>
#include <zlib.h>
using namespace std;
using Wide = __uint128_t;
using U = uint64_t;
using N = int64_t;
template<size_t K> using Point = array<int,K>;
template<size_t K> using Bag = array<U,K>;

void demand(bool cond, const char *reason){
    if(!cond) throw runtime_error(reason);
}
static U card(istringstream &s){
    string t;
    demand(bool(s >> t) && t.size()<=20,"index field");
    U x = 0;
    auto res=from_chars(t.data(),t.data()+t.size(),x);
    demand(res.ec==errc{} && res.ptr==t.data()+t.size() && to_string(x)==t,"unsigned decimal");
    return x;
}
template<size_t K>
vector<Point<K>> roots(const string &path,int count){
    // Read only the original dense C-order arrays. Each binary64 number
    // 4 through 8 is checked by its 64-bit pattern before any conversion.
    ifstream f(path,ios::binary);
    string header=string("\x93NUMPY\x01\0\x76\0",10)
       +"{'descr': '<f8', 'fortran_order': False, 'shape': ("+to_string(count)
       +", 2, "+to_string(K)+"), }";
    header.resize(127,' '); header+='\n';
    string bytes(128,'\0');
    demand(f.read(bytes.data(),128) && bytes==header,"NPY header");
    vector<Point<K>> v(count);
    vector<bool> used(1u<<(2*K));
    for(int id=0;id<count;++id){
        unsigned rank=0;
        for(int side=0;side<2;++side)for(size_t j=0;j<K;++j){
            unsigned char buf[8]; U bits=0;
            demand(bool(f.read(reinterpret_cast<char*>(buf),8)),"NPY payload");
            for(int k=7;k>=0;--k)bits=(bits<<8)+buf[k];
            constexpr U start=0x4010000000000000ull,unit=U(1)<<50;
            demand(bits>=start && bits<=start+4*unit && bits%unit==0,"integral grid");
            int a=int((bits-start)/unit);
            if(!side){
                demand(a<4,"lower grid digit");
                v[id][j]=4+a;
                rank=4*rank+a;
            }else demand(4+a==v[id][j]+1,"upper grid digit");
        }
        demand(!used.at(rank),"repeated root");
        if constexpr(K==6)demand(rank==unsigned(id),"wrong Level 4 order");
        used[rank]=true;
    }
    demand(f.peek()==EOF&&!f.bad(),"root length");
    return v;
}
enum Position { inside, thin, outside };
static inline Position triangle(N a,N b,N c,N scale){
    const N d=2*(a*b+b*c+c*a)-(a*a+b*b+c*c);
    demand(d>0,"triangle determinant");
    const N lhs=a*b*c, den=scale*d;
    // The margins used by the native branch. Wide integers avoid overflow.
    if(lhs>2*den && Wide(lhs-2*den)*1000000000u > Wide(2*den+scale*scale*scale))
        return outside;
    return 10*lhs>19*den ? thin : inside;
}

struct Face {
    Point<6> origin, length;
    U start, size, factor;
};
static bool triangle4(const Point<6>& p){
    return triangle(p[0],p[1],p[3],1024)==outside ||
           triangle(p[0],p[2],p[4],1024)==outside ||
           triangle(p[1],p[2],p[5],1024)==outside ||
           triangle(p[3],p[4],p[5],1024)==outside;
}
static Bag<11> walk4(const string& word,Point<6> p,U digest,U &maxfix,U &tria){
    constexpr U size=U(1)<<60;
    Face root{p,{},0,size,1};
    for(auto &x:root.origin)x*=1024;
    root.length.fill(1024);
    vector<Face> stack{root};
    U next=0,hash=0xcbf29ce484222325ull;
    Bag<11> items{};
    for(unsigned char op:word){
        demand(!stack.empty(),"Level 4 extra node");
        Face f=stack.back();stack.pop_back();
        auto &l=f.origin;auto &w=f.length;
        demand(f.start==next && f.size && f.start%f.size==0 && f.start+f.size<=size,"cell order");
        U prod=f.factor, fixed=0;
        for(int j=0;j<6;++j){
            int low=l[j], high=l[j]+w[j];
            demand(4096<=low && low<=high && high<=8192,"endpoints");
            if(w[j]){
                demand(has_single_bit(unsigned(w[j]))&&low%w[j]==0,"Level 4 dyadic");
                prod*=w[j];
            }else{
                demand(low==4096,"wrong fixed plane");
                ++fixed;
            }
            hash=(hash^low)*0x100000001b3ull;
            hash=(hash^high)*0x100000001b3ull;
        }
        demand(prod==f.size,"cell content");
        maxfix=max(maxfix,fixed);
        bool sym=l[0]+w[0]<*max_element(l.begin()+1,l.end())
              || l[1]+w[1]<*max_element(l.begin()+2,l.begin()+5);
        demand(sym==(op=='s'),"Level 4 symmetry");
        bool tr=!sym&&triangle4(l);
        demand(tr==(op=='t'),"Level 4 triangle");
        demand((fixed==6)==(op=='Z'),"regular point");
        if('0'<=op && op<='5'){
            unsigned j=op-'0';
            demand(w[j]>=2 && unsigned(max_element(w.begin(),w.end())-w.begin())==j,"Level 4 axis");
            ++items[8];
            w[j]/=2; f.size/=2;
            // The higher geometric child is visited first.
            Face lower=f; lower.start+=f.size;
            l[j]+=w[j]; stack.push_back(lower);stack.push_back(f);
        }else if(op>=129&&op<=191){
            ++items[9];
            for(int j=0;j<6;++j)if((op>>j)&1){
                demand(l[j]==4096&&w[j]>0,"forbidden collapse");
                f.factor*=w[j]; w[j]=0;
            }
            stack.push_back(f);
        }else{
            // The production trace has no unresolved leaves and no U.
            if(op=='s')++items[0];
            else if(op=='t'||op=='o'){++items[1];tria+=(op=='t');}
            else if('I'<=op&&op<='N'){
                demand(l[op-'I']>4096,"W includes the constrained face");
                ++items[3];
            }else if(op=='Z')++items[4];
            else if(op=='T')++items[5];
            else if(op=='V'){++items[6];++items[10];}
            else throw runtime_error("Level 4 unknown or unsupported symbol");
            next+=f.size;
        }
    }
    demand(hash==digest&&next==size&&stack.empty(),"incomplete Level 4 root or endpoint mismatch");
    return items;
}
static void four(const string &dir,const string &file){
    auto boxes=roots<6>(file,4096);
    ifstream idx(dir+"/index.txt"),raw(dir+"/trace.bin",ios::binary);
    Bag<11> sum{};
    U maxfix=0,tria=0,uf=0,visits=0;
    for(int i=0;i<4096;++i){
        string line;
        demand(bool(getline(idx,line))&&!idx.eof()&&line.size()<700,"index length");
        istringstream s(line);
        demand(card(s)==U(i),"Level 4 number");
        U n=card(s),hash=card(s),flag=card(s);
        demand(n>0&&n<=12242616-visits&&flag<=1,"Level 4 limits");
        string v;
        demand(bool(s>>v)&&v.size()<=32&&v.find_first_not_of("0123456789e+-.")==string::npos,"margin field");
        size_t end=0;
        double margin=stod(v,&end);
        demand(end==v.size()&&isfinite(margin)&&margin>=0,"margin range");
        string word(n,'\0');
        demand(bool(raw.read(word.data(),n)),"insufficient trace");
        auto cnt=walk4(word,boxes[i],hash,maxfix,tria);
        demand((cnt[6] ? margin>=1.65e-10 : margin==0),"invalid margin sign");
        demand(1+2*cnt[8]+cnt[9]==n,"Level 4 node identity");
        for(size_t j=0;j<cnt.size();++j){
            demand(card(s)==cnt[j],"Level 4 per-root count");sum[j]+=cnt[j];
        }
        demand(s.peek()==EOF,"Level 4 extra field");
        visits+=n; uf+=flag;
    }
    demand(!idx.bad()&&idx.peek()==EOF&&!raw.bad()&&raw.peek()==EOF,"Level 4 padding");
    demand(sum==Bag<11>{448758,275473,0,747,1,4601964,796201,0,6119048,424,796201},"Level 4 totals");
    demand(maxfix==6&&tria==16952&&uf==548&&visits==12242616,"Level 4 census");
    cout<<"PASS_INTERVALS4 roots=4096 visits="<<visits<<" triangle="<<tria<<" otherOut="<<sum[1]-tria
        <<" collapsed="<<sum[9]<<" maxFixed="<<maxfix<<" UFroots="<<uf<<" massBits=60\n";
}

constexpr Wide unit5=Wide(1)<<90;
constexpr unsigned n5=41959;
static int trailing(Wide i){
    demand(i!=0,"zero address");
    return U(i)?countr_zero(U(i)):64+countr_zero(U(i>>64));
}
static string wordOf(Wide cursor,int depth){
    string ans(depth,'0');
    for(int j=0;j<depth;++j)if((cursor>>(89-j))&1)ans[j]='1';
    return ans;
}
static Wide startOf(const string& addr){
    demand(addr.size()<=90 && addr.find_first_not_of("01")==string::npos,"binary address");
    Wide i=0;
    for(char c:addr)i=2*i+unsigned(c-'0');
    return i<<(90-addr.size());
}
struct Cube {
    Point<10> lo,hi;
    bool excludes()const{
        if(hi[7]<lo[8] || hi[8]<lo[9])return true;
        if(hi[1]+hi[2]+hi[3]<lo[4]+lo[5]+lo[6])return true;
        return hi[0]<*max_element(lo.begin()+1,lo.end());
    }
    Position triangles()const{
        constexpr int triples[10][3]={{0,1,4},{0,2,5},{0,3,6},{1,2,7},{1,3,8},{2,3,9},
                                      {4,5,7},{4,6,8},{5,6,9},{7,8,9}};
        Position p=inside;
        for(auto &j:triples){
            p=max(p,triangle(lo[j[0]],lo[j[1]],lo[j[2]],512));
            if(p==outside)return p;
        }
        return p;
    }
};
// The j-th coordinate receives bits j,j+10,...,j+80 of each address,
// starting at its most significant bit. All unused digits must be zero.
struct Morton {
    uint16_t digit[9][1024][10]{};
    Point<10> widths[91]{};
    Morton(){
        for(int k=0;k<9;++k)for(int a=0;a<1024;++a)for(int j=0;j<10;++j)
            digit[k][a][j]=((a>>(9-j))&1)<<(8-k);
        for(int d=0;d<=90;++d){
            Wide prod=1;
            for(int j=0;j<10;++j){
                widths[d][j]=512>>((d+9-j)/10);
                prod*=widths[d][j];
            }
            demand(prod==unit5>>d,"interleaved integer volume");
            if(d<90)demand(max_element(widths[d].begin(),widths[d].end())-
                widths[d].begin()==d%10,"first widest");
        }
    }
    Cube locate(const Point<10>& base,Wide addr,int depth)const{
        demand(depth>=0&&depth<=90&&addr<unit5&&!(addr&((unit5>>depth)-1)),"dyadic alignment");
        Cube b;
        for(int j=0;j<10;++j)b.lo[j]=base[j]*512;
        for(int k=0;10*k<depth;++k){
            auto &s=digit[k][(addr>>(80-10*k))&1023];
            for(int j=0;j<10;++j)b.lo[j]+=s[j];
        }
        for(int j=0;j<10;++j){
            b.hi[j]=b.lo[j]+widths[depth][j];
            demand(b.hi[j]<=512*(base[j]+1) && (b.lo[j]&(widths[depth][j]-1))==0,"interleaving");
        }
        return b;
    }
};
static const Morton locate;
static vector<Point<10>> census(const string& file){
    auto v=roots<10>(file,n5);
    vector<bool> represented(1u<<20);
    for(auto& p:v){
        unsigned r=0;
        for(int x:p)r=(r<<2)+unsigned(x-4);
        represented[r]=true;
    }
    unsigned a=0,b=0,kept=0;
    for(unsigned i=0;i<represented.size();++i){
        Point<10> p;
        for(int j=0;j<10;++j)p[j]=4+((i>>(18-2*j))&3);
        Cube box=locate.locate(p,0,0);
        bool s=box.excludes();
        bool t=!s&&box.triangles()==outside;
        demand(represented[i]==(!s&&!t),"omitted or surplus root");
        a+=s;b+=t;kept+=represented[i];
    }
    demand(a==739263&&b==267354&&kept==n5,"initial cube totals");
    cout<<"Level 5 unit boxes "<<represented.size()<<" symmetry "<<a
        <<" triangles "<<b<<" retained "<<kept<<endl;
    return v;
}

struct Database {
    sqlite3 *db=nullptr;
    sqlite3_stmt *rows=nullptr;
    explicit Database(const string& path,const string& digest){
        demand(sqlite3_open_v2(path.c_str(),&db,SQLITE_OPEN_READONLY,nullptr)==SQLITE_OK,"database");
        demand(sqlite3_exec(db,"BEGIN",nullptr,nullptr,nullptr)==SQLITE_OK,"transaction");
        scalar("PRAGMA integrity_check","ok");
        scalar("SELECT digest FROM metadata",digest);
        query("SELECT id,address,word,todo,n,uf FROM proof ORDER BY id,address");
    }
    void query(const char* s){
        demand(!rows&&sqlite3_prepare_v2(db,s,-1,&rows,nullptr)==SQLITE_OK,"query");
    }
    bool step(){
        int status=sqlite3_step(rows);
        demand(status==SQLITE_ROW||status==SQLITE_DONE,"read");
        return status==SQLITE_ROW;
    }
    void end(){
        demand(sqlite3_finalize(rows)==SQLITE_OK,"statement exit");
        rows=nullptr;
    }
    void scalar(const char* s,const string& want){
        query(s);
        demand(step()&&sqlite3_column_type(rows,0)==SQLITE_TEXT,"scalar");
        auto data=reinterpret_cast<const char*>(sqlite3_column_text(rows,0));
        int len=sqlite3_column_bytes(rows,0);
        demand(data && size_t(len)==want.size() && !memcmp(data,want.data(),len) && !step(),"identity");
        end();
    }
    int natural(int k,int minVal,int maxVal)const{
        demand(sqlite3_column_type(rows,k)==SQLITE_INTEGER,"integer required");
        auto x=sqlite3_column_int64(rows,k);
        demand(x>=minVal && x<=maxVal,"integer range");
        return int(x);
    }
    string blob(int k,int maxLen)const{
        demand(sqlite3_column_type(rows,k)==SQLITE_BLOB,"binary field");
        const char* p=static_cast<const char*>(sqlite3_column_blob(rows,k));
        int len=sqlite3_column_bytes(rows,k);
        demand(len>=0&&len<=maxLen&&(!len||p),"blob length");
        return len?string(p,len):string();
    }
    void close(){
        end();
        demand(sqlite3_exec(db,"ROLLBACK",nullptr,nullptr,nullptr)==SQLITE_OK,"end read");
        demand(sqlite3_close(db)==SQLITE_OK,"close");
        db=nullptr;
    }
    ~Database(){if(rows)sqlite3_finalize(rows);if(db)sqlite3_close(db);}
};
static string expand(const string& compressed,int n){
    string out(2*n+2,'\0');
    uLong nsrc=compressed.size(); uLongf ndst=out.size();
    auto st=uncompress2(reinterpret_cast<Bytef*>(out.data()),&ndst,
                reinterpret_cast<const Bytef*>(compressed.data()),&nsrc);
    demand(st==Z_OK&&nsrc==compressed.size() && ndst>=unsigned(n)&&ndst<out.size(),"deflate stream");
    out.resize(ndst);
    return out;
}
struct AddressCount {
    set<string> open{""};
    Bag<7> freq{};
    Wide done=0;
    U rows=0,uf=0;
    int maxlevel=0;
    void parse(const Point<10>& base,const string &addr,const string& stream,
               const string &advertised,int count,int under,int cap){
        demand(open.erase(addr)==1,"prefix was not pending");
        const Wide first=startOf(addr),end=first+(unit5>>addr.size());
        int level=int(addr.size());
        Wide cursor=first;
        string produced;
        int n=0,splits=0;
        for(char op:stream){
            demand(cursor<end,"extra symbol");
            maxlevel=max(maxlevel,level);
            if(op=='!'){
                demand(size_t(level)>addr.size() && count==cap,"invalid continuation");
                string child=wordOf(cursor,level);
                demand(child.starts_with(addr)&&open.insert(child).second,"frontier collision");
                if(!produced.empty())produced+='\n';
                produced+=child.substr(addr.size());
            }else{
                ++n;
                Cube cell=locate.locate(base,cursor,level);
                const bool sym=cell.excludes();
                demand(sym==(op=='0'),"symmetry equivalence");
                Position pos=sym?inside:cell.triangles();
                demand(pos!=outside||op=='1',"triangle equivalence");
                if('a'<=op&&op<='j'){
                    demand(level<90&&op-'a'==level%10,"wrong split instruction");
                    ++freq[6];++splits;++level;
                    continue;
                }
                int k=-1;
                if(op=='0')k=0;
                if(op=='1')k=(pos==outside?1:2);
                if(op=='2')k=3;
                if(op=='4'){
                    demand(cell.hi[0]>3840,"flat trigger");
                    k=4;
                }
                if(op=='5'){
                    demand(pos==thin||5*(*max_element(cell.lo.begin(),cell.lo.end()))>38*512,
                        "thin trigger");
                    k=5;
                }
                demand(k>=0,"unsupported leaf");
                ++freq[k];
                done+=unit5>>level;
            }
            cursor+=unit5>>level;
            demand(cursor<=end,"fragment overrun");
            if(cursor<end)level=90-trailing(cursor);
        }
        demand(n==count && stream.size()==size_t(2*splits+1) && cursor==end,"word balance");
        demand(advertised==produced,"address list mismatch");
        ++rows;uf+=under;
    }
    void check(bool complete)const{
        Wide missing=0;
        for(const auto &t:open)missing+=unit5>>t.size();
        demand(missing+done==unit5,"wrong mass");
        if(complete)demand(open.empty()&&rows&&done==unit5,"missing coverage");
        demand(accumulate(freq.begin(),freq.end(),U(0))+open.size()==1+2*freq[6],"task balance");
    }
};

static void five(const string &dir,const string &file,const string& digest,bool complete,const string& save){
    demand(digest.size()==64&&digest.find_first_not_of("0123456789abcdef")==string::npos,"digest format");
    auto boxes=census(file);
    Database db(dir+"/visits.sqlite",digest);
    bool next=db.step();
    ofstream out(save);
    demand(out.good(),"write counts");
    int cap=complete?124000:3000;
    Bag<7> totals{};
    U missed=0,fragments=0,closed=0,under=0,initial=0;
    int maxlevel=0;
    for(unsigned i=0;i<n5;++i){
        AddressCount item;
        while(next&&db.natural(0,0,n5-1)==int(i)){
            int n=db.natural(4,1,cap);
            item.parse(boxes[i],db.blob(1,90),expand(db.blob(2,2*cap+4096),n),
                        db.blob(3,2*cap+256000),n,db.natural(5,0,1),cap);
            next=db.step();
        }
        if(next)demand(db.natural(0,0,n5-1)>int(i),"task order");
        item.check(complete);
        if(!item.rows){++initial;continue;}
        closed+=item.open.empty();
        missed+=item.open.size();
        maxlevel=max(maxlevel,item.maxlevel);
        fragments+=item.rows;
        under+=item.uf;
        out<<i;
        for(int j=0;j<7;++j){
            totals[j]+=item.freq[j];out<<' '<<item.freq[j];
        }
        out<<'\n';
    }
    demand(!next,"trailing records");
    db.close();
    out.close();
    demand(out.good(),"counter file");
    cout<<"fragments "<<fragments<<" underflow "<<under<<" closed "<<closed
        <<" absent "<<initial<<" pending "<<missed<<" depth "<<maxlevel<<"\n";
    cout<<"sym tri tm V F01 TH split";for(auto v:totals)cout<<' '<<v;cout<<'\n';
    if(complete){
        demand(!missed&&!initial&&closed==n5,"incomplete production");
        demand(totals==Bag<7>{16087548,4887756,52702096,101886407,7412341,26187128,209121317},"production totals");
        cout<<"PASS_INTERVALS5 roots=41959 visits=418284593 massBits=90\n";
    }else{
        demand(initial==41957&&closed==0&&missed==877&&fragments==22&&under==8&&maxlevel==29,"pilot shape");
        demand(totals==Bag<7>{6586,169,14625,11141,0,0,33396},"pilot totals");
        cout<<"PILOT_ONLY roots=2 visits=65917 pending=877\n";
    }
}
int main(int argc,char** argv){
    try {
        demand(argc>=2,"operation");
        const string m=argv[1];
        if(m=="four"&&argc==4)four(argv[2],argv[3]);
        else if((m=="pilot"||m=="five")&&argc==6)five(argv[2],argv[3],argv[4],m=="five",argv[5]);
        else throw runtime_error("usage: four DIR NPY, or five|pilot DIR NPY SHA256 OUTPUT");
    } catch(const exception& e) {cerr<<"REJECT "<<e.what()<<'\n';return 2;}
    return 0;
}
