// Independent parser. No includes from the cover, enclosures or observer.
// Coordinates use integer units of 1/1024; each root has side 1024.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <sstream>
#include <fstream>
#include <vector>
#include <stdexcept>
#include <charconv>
#include <cmath>
using namespace std;
using Box4=array<int,12>;
using U=uint64_t;
constexpr U WHOLE=U(1)<<60;
void check(bool k,const char*msg){if(!k)throw runtime_error(msg);}
template<typename T> T parse(const string &s){
    T out{};
    auto [p,e]=from_chars(s.data(),s.data()+s.size(),out);
    check(e==errc()&&p==s.data()+s.size(),"invalid integer");return out;
}
template<typename T> T field(istringstream& in){string s;check(bool(in>>s),"short index");return parse<T>(s);}
bool tri(const Box4& b){
    for(auto q:array<array<int,3>,4>{{{0,1,3},{0,2,4},{1,2,5},{3,4,5}}}){
        int64_t a=b[2*q[0]],u=b[2*q[1]],c=b[2*q[2]];
        if(a*u*c>2048*(4*(a*u+u*c+c*a)-(a+u+c)*(a+u+c)))return true;
    }
    return false;
}
struct Trace{
    const vector<uint8_t>& data;
    U at=0,sig=14695981039346656037ull,free_cells=0,faces=0;
    array<U,11> counts{};
    int deepest=0;
    U decode(Box4 b,int depth=0){
        check(depth<=66&&at<data.size(),"truncated tree or excessive depth");
        deepest=max(deepest,depth);
        int widest=-1,axis=-1;
        bool sym=false,regular=true;
        U area=1;
        for(int i=0;i<6;i++){
            int a=b[2*i],z=b[2*i+1],w=z-a;
            check(a>=4096&&z<=8192&&w>=0&&!(w&(w-1))&&(!w?a==4096:a%w==0),"off-grid");
            if(i&&b[1]<a)sym=true;
            if(i>=2&&i<=4&&b[3]<a)sym=true;
            if(z>4096)regular=false;
            if(w>widest){widest=w;axis=i;}
            area*=max(1,w);
        }
        for(int a:b)sig=(sig^a)*1099511628211ull;
        int v=data[at++];
        check(sym==(v=='s'),"symmetry leaf");
        if(v=='s'){counts[0]++;return area;}
        if(v=='t'){check(tri(b),"triangle exclusion");counts[1]++;return area;}
        check(regular==(v=='Z'),"regular point");
        if(v=='Z'){counts[4]++;return area;}
        if(v>='0'&&v<='5'){
            check(v-'0'==axis&&widest>=2,"split choice");
            counts[8]++;
            int t=axis*2;
            int cut=(b[t]+b[t+1])/2;
            auto a=b;
            a[t]=cut;b[t+1]=cut;
            U hi=decode(a,depth+1);
            U lo=decode(b,depth+1);
            check(hi==area/2&&lo==area/2,"binary volume");
            return hi+lo;
        }
        if(v>128&&v<192){
            U shrink=1;
            for(int i=0;i<6;i++)if(v&(1<<i)){
                check(b[2*i]==4096&&b[2*i+1]>4096,"collapse face");
                shrink*=b[2*i+1]-4096;
                b[2*i+1]=4096;
            }
            counts[9]++;faces++;
            U child=decode(b,depth+1);
            check(area==shrink*child,"relative face volume");
            return area;
        }
        if(v=='o')counts[1]++;
        else if(v=='T')counts[5]++;
        else if(v=='V'){counts[6]++;counts[10]++;}
        else if(v>='A'&&v<='F')counts[2]++;
        else if(v>='I'&&v<='N'){check(b[(v-'I')*2]>4096,"W closed face");counts[3]++;}
        else throw runtime_error("unsupported leaf");
        free_cells++;
        return area;
    }
};
int main(int argc,char**argv){
    try{
        check(argc==4,"usage tree4 DIRECTORY FIRST LAST");
        string base=argv[1];int f=parse<int>(argv[2]),l=parse<int>(argv[3]);
        check(f>=0&&l>f&&l<=4096,"range");
        ifstream raw(base+"/trace.bin",ios::binary),index(base+"/index.txt");
        check(raw.good()&&index.good(),"trace or index");
        U total=0,under=0;int depth=0;array<U,11> tally{};
        double margin=1e100;
        for(int i=f;i<l;i++){
            string line;
            check(bool(getline(index,line))&&line.size()<1000,"index line");
            istringstream s(line);
            int id=field<int>(s);U n=field<U>(s),sig=field<U>(s);
            int flag=field<int>(s);double vlo=-1;
            check(id==i&&n>0&&n+total<=25000000&&flag>=0&&flag<=1,"index fields");
            check(bool(s>>vlo)&&isfinite(vlo)&&vlo>=0,"Arb record");
            vector<uint8_t> v(n);
            check(bool(raw.read(reinterpret_cast<char*>(v.data()),n)),"raw size");
            Box4 b{};
            int id0=id;
            for(int j=5;j>=0;--j){
                b[j*2]=(4+id0%4)*1024;b[j*2+1]=b[j*2]+1024;id0/=4;
            }
            Trace tree{v};
            check(tree.decode(b)==WHOLE&&tree.at==n&&sig==tree.sig,"volume, endpoints or length");
            for(int j=0;j<11;j++){
                U val=field<U>(s);check(val==tree.counts[j],"wrong leaf count");
                tally[j]+=val;
            }
            s>>ws;check(s.eof(),"extra field");
            check(n==1+2*tree.counts[8]+tree.counts[9],"node identity");
            check((tree.counts[6]>0)==(vlo>0),"Arb margin");
            if(vlo>0)margin=min(margin,vlo);
            total+=n;under+=flag;depth=max(depth,tree.deepest);
        }
        check(raw.peek()==EOF&&!raw.bad()&&index.peek()==EOF&&!index.bad(),"trailing data");
        check(!tally[7]&&total==l-f+2*tally[8]+tally[9]&&tally[6]==tally[10],"inventory");
        cout<<"visits "<<total<<" underflow roots "<<under<<" depth "<<depth<<" V-min "<<(tally[6]?margin:0)<<"\n";
        cout<<"counts";for(U v:tally)cout<<" "<<v;cout<<"\n";
        cout<<((f==0&&l==4096)?"L4 COMPLETE TILING ":"L4 PARTIAL TILING ")<<f<<" "<<l<<"\n";return 0;
    }catch(exception const&e){cerr<<"reject "<<e.what()<<"\n";return 2;}
}

