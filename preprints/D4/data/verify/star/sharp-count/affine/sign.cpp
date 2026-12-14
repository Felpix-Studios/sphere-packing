// Exact homogeneous coefficient subdivision. Reads scaled integer coefficients for
// F and G of the same multidegree. Proves F<=0 wherever G>=0 on the unit cube.
// The two scalings may be different positive integers.
#include <flint/fmpz.h>
#include <iostream>
#include <vector>
#include <string>
#include <array>
#include <stdexcept>
#include <algorithm>
using namespace std;
struct Z {
    fmpz_t x;
    Z(){fmpz_init(x);}
    Z(Z const& z){fmpz_init_set(x,z.x);}
    Z& operator=(Z const& z){fmpz_set(x,z.x);return *this;}
    ~Z(){fmpz_clear(x);}
    int sign()const{return fmpz_sgn(x);}
};
using Vec=vector<Z>;
int dim[3],stride_[3]; unsigned long bin[48][48];
long nodes=0,bydom=0,byval=0,bylambda=0;
int depth=0;
void require(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
void readvec(Vec& a){
    string s;
    for(auto &z:a){
        require(bool(cin>>s) && !s.empty() && s.size()<4000 && s.find_first_not_of("0123456789",s[0]=='-')==string::npos,"integer");
        require(!fmpz_set_str(z.x,s.c_str(),10),"fmpz");
    }
}
// L_i = 2^(n-i) sum_{j<=i} binom(n-j,i-j) F_j
// R_i = 2^i sum_{j>=i} binom(j,i) F_j
void halve(const Vec& F,Vec& L,Vec& R,int ax){
    int m=dim[ax],n=m-1,h=stride_[ax];
    for(int o=0;o<(int)F.size();o+=m*h)for(int r=o;r<o+h;r++){
        for(int i=0;i<=n;i++){
            auto l=L[r+i*h].x, u=R[r+i*h].x;
            for(int j=0;j<=i;j++)fmpz_addmul_ui(l,F[r+j*h].x,bin[n-j][i-j]);
            for(int j=i;j<=n;j++)fmpz_addmul_ui(u,F[r+j*h].x,bin[j][i]);
            fmpz_mul_2exp(l,l,n-i); fmpz_mul_2exp(u,u,i);
        }
    }
}
bool one_price(const Vec& F,const Vec& G){
    // For every positive F_i require negative G_i. Pick max F_i/(-G_i).
    int k=-1; Z a,b;
    for(int i=0;i<(int)F.size();i++) if(F[i].sign()>0){
        if(G[i].sign()>=0)return false;
        if(k>=0){
            fmpz_mul(a.x,F[i].x,G[k].x);
            fmpz_mul(b.x,F[k].x,G[i].x);
            if(fmpz_cmp(a.x,b.x)>=0)continue;
        }
        k=i;
    }
    require(k>=0,"positive coefficient missing");
    for(int i=0;i<(int)F.size();i++)if(G[i].sign()>0){
        fmpz_mul(a.x,F[i].x,G[k].x);
        fmpz_mul(b.x,F[k].x,G[i].x);
        if(fmpz_cmp(a.x,b.x)<0)return false;
    }
    return true;
}
void cover(const Vec& F,const Vec& G,int d){
    require(++nodes<2000000 && d<90,"unresolved box");
    depth=max(depth,d);
    if(all_of(F.begin(),F.end(),[](auto& z){return z.sign()<=0;})){byval++;return;}
    if(all_of(G.begin(),G.end(),[](auto& z){return z.sign()<0;})){bydom++;return;}
    if(one_price(F,G)){bylambda++;return;}
    int first=(dim[2]>dim[1]?6:0);
    int axis=d<first?2:(d-first)%3; size_t s=F.size();
    Vec l(s),r(s),a(s),b(s);
    halve(F,l,r,axis);halve(G,a,b,axis);
    cover(l,a,d+1);cover(r,b,d+1);
}
int main(){
    try{
        for(int n=0;n<48;n++){
            bin[n][n]=bin[n][0]=1;
            for(int r=1;r<n;r++)bin[n][r]=bin[n-1][r-1]+bin[n-1][r];
        }
        long n=1;
        for(int& i:dim){require(bool(cin>>i)&&1<=i&&i<=48,"shape");n*=i;}
        stride_[2]=1; stride_[1]=dim[2]; stride_[0]=dim[2]*dim[1];
        Vec F(n),G(n); readvec(F); readvec(G);
        string extra; require(!(cin>>extra)&&cin.eof(),"trailing data");
        cover(F,G,0);
        require(nodes==2*(bydom+byval+bylambda)-1 && byval+bylambda>0,"counts");
        cout<<"PASS "<<nodes<<" "<<byval<<" "<<bydom<<" "<<bylambda<<" "<<depth<<"\n";
        return 0;
    }catch(const exception& ex){cerr<<"FAIL "<<ex.what()<<"\n";return 1;}
}
