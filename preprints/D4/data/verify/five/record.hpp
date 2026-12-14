#include <cfenv>
#include <memory>
#include <string>
#include <stdexcept>
#include <cstdio>
#include <limits>
#include <algorithm>
#include <array>
#include <utility>
#include <cstdint>
#include <vector>
using std::string;
namespace {
inline void require(bool test, const char* msg){ if(!test)throw std::runtime_error(msg); }
struct Record{
    int child=-1,depth=-1;
    uint8_t kind=0;
    uint16_t lo[10],hi[10];
};
struct Recorder{
    std::vector<Record> log;
    unsigned char *ptr;
    string frontier;
    int count[18]={};
    template<class T> int add(T const& b,int ch){
        require(b.trace_id>=0&&size_t(b.trace_id)<log.size(),"bad id");
        auto& v=log[b.trace_id];
        require(!v.kind,"record twice");v.kind=ch;v.depth=b.depth;
        for(int i=0;i<10;i++){
            double x=b.lo[i]*512,y=b.hi[i]*512;
            require(x>=2048&&x<y&&y<=4096,"bad endpoints");
            v.lo[i]=(int)x;v.hi[i]=(int)y;
            require(x==v.lo[i]&&y==v.hi[i],"off-grid endpoint");
        }
        if(ch>='a'&&ch<='j'){
            int id=log.size();v.child=id;log.resize(id+2);
            return id;
        }
        return -1;
    }
    void check(int i, int depth, std::array<int,10> lo, std::array<int,10> hi, string& path){
        require(i>=0&&size_t(i)<log.size(),"node");auto& v=log[i];
        require(v.depth==depth&&depth<=90&&v.kind,"depth");
        int widest=0;
        for(int j=0;j<10;j++){
            require(v.lo[j]==lo[j]&&v.hi[j]==hi[j],"endpoint replay");
            if(hi[j]-lo[j]>hi[widest]-lo[widest])widest=j;
        }
        const int ch=v.kind;
        *ptr++=ch;v.kind=0;
        if(ch>='a'&&ch<='j'){
            int j=ch-'a';count[10]++;
            require(j==widest&&j==depth%10&&((hi[j]-lo[j])%2==0),"split axis");
            int mid=(lo[j]+hi[j])/2;
            auto midhi=hi;midhi[j]=mid;path.push_back('0');
            check(v.child,depth+1,lo,midhi,path);
            lo[j]=mid;path.back()='1';
            check(v.child+1,depth+1,lo,hi,path);
            path.pop_back();return;
        }
        require(v.child==-1,"leaf child");
        if(ch=='!'){
            require(!path.empty(),"empty prefix");frontier+=path;frontier.push_back('\n');count[11]++;return;
        }
        int k=ch-'0'; require(k==0||k==1||k==2||k==4||k==5,"unapproved leaf");
        count[k]++;
    }
};
thread_local Recorder* writer=nullptr;
}
