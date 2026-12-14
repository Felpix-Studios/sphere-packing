// Certify all geometric exclusions and mean-value domains in the four-site stream.
// Integers only. The two other decoders independently check the index and cells.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using Edges=array<int,6>;
using Matrix=array<array<int64_t,4>,4>;
static void require(bool t,const char* what) { if(!t)throw runtime_error(what); }
// 2048 times K, indexed lexicographically by pairs. For n<=4 the
// determinant has absolute value <= 4! * 4096^4 < 2^53.
static int64_t minor(const Matrix &a,int n) {
    array<int,4> p{0,1,2,3};
    int64_t total=0;
    do {
        int64_t mon=1;
        for(int i=0;i<n;i++) {
            mon*=a[i][p[i]];
            for(int j=0;j<i;++j)if(p[j]>p[i])mon=-mon;
        }
        total+=mon;
    }while(next_permutation(p.begin(),p.begin()+n));
    return total;
}
static bool legal(const Edges &d) {
    Matrix a{};
    int k=0;
    for(int i=0;i<4;i++){
        a[i][i]=4096;
        for(int j=i+1;j<4;j++){
            require(d[k]>=4096&&d[k]<=8192,"range");
            a[i][j]=a[j][i]=4096-d[k++];
        }
    }
    return minor(a,2)>0&&minor(a,3)>0&&minor(a,4)>0;
}
static int value_domain(const Edges &l,const Edges &h) {
    if(!legal(l))return 0;
    require(legal(h),"mean-value domain straddles boundary");
    return 1;
}
struct Cover {
    istream &in;
    int at=0, outside=0, whole=0, empty=0, leaves=0, regular=0, binary=0, unary=0;
    void node(Edges l,Edges h,int depth=0) {
        require(++at<=12242616&&depth<=66,"depth or size");
        int op=in.get();
        require(op>=0,"truncated");
        int widest=0;
        for(int i=0;i<6;i++){
            require(4096<=l[i]&&l[i]<=h[i]&&h[i]<=8192,"bounds");
            if(h[i]-l[i]>h[widest]-l[widest])widest=i;
        }
        if(op>='0'&&op<='5'){
            int j=op-'0';
            require(j==widest&&l[j]<h[j]&&((l[j]+h[j])%2)==0,"split");
            ++binary;
            Edges a=l,b=h;
            a[j]=b[j]=(l[j]+h[j])/2;
            node(a,h,depth+1);node(l,b,depth+1);
        }else if(op>=129&&op<=191){
            ++unary;
            for(int j=0;j<6;j++)if(op&(1<<j)){
                require(l[j]==4096&&h[j]>4096,"contact");
                h[j]=4096;
            }
            node(l,h,depth+1);
        }else{
            ++leaves;
            if(op=='t'||op=='o'){require(!legal(l),"false exclusion");++outside;}
            else if(op=='V'){
                if(value_domain(l,h))++whole;
                else ++empty;
            }else if(op=='Z'){
                for(int i=0;i<6;i++)require(h[i]==4096,"nonregular");
                ++regular;
            }else if(op>='I'&&op<='N')require(l[op-'I']>4096,"free positive derivative");
            else require(op=='s'||op=='T',"unsupported leaf");
        }
    }
};
int main(int argc,char **argv) {
    try {
        require(argc==2,"expected trace");
        Edges c{4096,4096,4096,4096,4096,4096}, bad=c, flat=c;
        flat[0]=8192;bad.fill(8192);
        require(legal(c)&&!legal(flat)&&!legal(bad),"pivot controls");
        require(value_domain(flat,bad)==0&&value_domain(c,c)==1,"positive controls");
        bool refused=false;
        try{value_domain(c,flat);}catch(const runtime_error&){refused=true;}
        require(refused,"accepted boundary");
        ifstream stream(argv[1],ios::binary);require(stream.good(),"input");
        Cover a{stream};
        for(int i=0;i<4096;++i){
            int v=i; Edges l{},h{};
            for(int j=5;j>=0;--j){l[j]=4096+(v%4)*1024;h[j]=l[j]+1024;v/=4;}
            a.node(l,h);
        }
        require(stream.peek()==EOF&&!stream.bad(),"padding");
        require(a.at==12242616&&a.outside==275473&&a.whole+a.empty==796201&&a.regular==1&&
            a.unary==424&&a.binary==6119048&&a.leaves==4096+a.binary,"counts");
        cout<<"PASS_DOMAINS4 nodes="<<a.at<<" outside="<<a.outside<<" whole="<<a.whole
            <<" empty="<<a.empty<<" regular=1 unary=424 binary=6119048\n";
        return 0;
    }catch(const exception &e){cerr<<"REJECT "<<e.what()<<'\n';return 2;}
}
