// Exact expansion of sums of squares of sparse Chebyshev tensor products.
// Each block consists of a positive integer Gram H and polynomials given in
// column format B_i. Each column corresponds to a multi-index i. The sum is
// sum_{i,j} T_i T_j B_i^T H B_j. Coefficients are returned summed by orbit.
// Dividing by orbit sizes gives the Reynolds average. No equivariance needed.
#include <gmpxx.h>
#include <flint/fmpz.h>
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
#include <limits>
#include <numeric>
using namespace std;
using E=array<int,6>;
static void check(bool b,const string& s){if(!b)throw runtime_error(s);}
static string item(){
    string x;check(bool(cin>>x)&&x.size()<=256,"missing or overlong field");
    return x;
}
static int num(int a,int b){
    auto x=item();int k=0;auto z=from_chars(x.data(),x.data()+x.size(),k);
    check(z.ec==errc()&&z.ptr==x.data()+x.size()&&a<=k&&k<=b&&x==to_string(k),"integer or range");return k;
}
static mpz_class big(){
    auto x=item();
    size_t first=x[0]=='-';
    check(x.size()>first&&x.find_first_not_of("0123456789",first)==string::npos,"nonintegral entry");
    mpz_class q(x,10);check(q.get_str()==x,"noncanonical integer");return q;
}
static long small(){
    auto q=big();check(q.fits_slong_p()&&q!=0&&q!=numeric_limits<long>::min(),"basis value");
    return q.get_si();
}
static int comb[25][8];
static inline int number(const E& a,int d){
    int s=0,k=0;
    for(int i=0;i<d;i++){s+=a[i];k+=comb[s+i][i+1];}
    return k;
}
static int deg(const E& a){return accumulate(a.begin(),a.end(),0);}
static int edge(int i,int j,int n){
    if(i>j)swap(i,j);
    return i*(2*n-i-1)/2+j-i-1;
}
struct Var {
    int n,d,D,size;
    vector<E> power;
    vector<int> orbit,sizes;
    vector<mpz_class> value;
    vector<E> actions;
    Var(int arity,int degree):n(arity),d(n*(n-1)/2),D(degree),size(comb[d+D][d]),power(size),orbit(size,-1),sizes(size),value(size){
        E r={0,1,2,3,4,5};
        do{
            E perm{};
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)perm[edge(i,j,n)]=edge(r[i],r[j],n);
            actions.push_back(perm);
        }while(next_permutation(r.begin(),r.begin()+n));
        E a{};recurse(0,D,a);
        check(accumulate(sizes.begin(),sizes.end(),0)==size,"orbit count");
        for(int i=0;i<size;i++)check(orbit[i]>=0&&orbit[i]<=i&&sizes[orbit[i]]>0&&number(power[i],d)==i,"orbit rank");
    }
    void recurse(int i,int bound,E& a){
        if(i<d){
            for(a[i]=0;a[i]<=bound;a[i]++)recurse(i+1,bound-a[i],a);
            a[i]=0;
        }else{
            int k=number(a,d);check(0<=k&&k<size&&orbit[k]==-1,"multi-index collision");
            power[k]=a;
            int cand=k;
            for(const E& p:actions){
                E q{};for(int j=0;j<d;j++)q[j]=a[p[j]];
                cand=min(cand,number(q,d));
            }
            orbit[k]=cand;sizes[cand]++;
        }
    }
    // Product formula at a common extra denominator 2^d. No duplicate
    // branches when a coordinate has a degree-zero Chebyshev polynomial.
    inline void add(const E& a,const E& b,mpz_class& z,bool twice){
        int both=0;
        E e{},alt{},id{};
        for(int k=0;k<d;k++){
            e[k]=a[k]+b[k];
            if(a[k]&&b[k]){id[both]=k;alt[both++]=abs(a[k]-b[k]);}
        }
        z<<=(d-both+int(twice));
        expand(e,alt,id,both,z);
    }
    inline void expand(E& e,const E& alt,const E& id,int remaining,const mpz_class& z){
        if(!remaining){
            int k=orbit[number(e,d)];
            value[k]+=z;return;
        }
        int i=remaining-1,j=id[i],hold=e[j];
        expand(e,alt,id,i,z);
        e[j]=alt[i];expand(e,alt,id,i,z);e[j]=hold;
    }
    void write()const{
        int count=0;
        for(int i=0;i<size;i++)if(sizes[i]>0)count++;
        cout<<"POLY "<<d<<" "<<D<<" "<<count<<"\n";
        for(int i=0;i<size;i++)if(sizes[i]>0){
            for(int j=0;j<d;j++)cout<<power[i][j]<<' ';
            cout<<sizes[i]<<' '<<value[i]<<'\n';
        }
        cout<<"END_POLY\n";
    }
};
struct Col { int index; vector<pair<int,long>> coef; };
static inline void accumulate_product(mpz_class& a,const mpz_class& b,long c){
    if(c>0)mpz_addmul_ui(a.get_mpz_t(),b.get_mpz_t(),c);
    else mpz_submul_ui(a.get_mpz_t(),b.get_mpz_t(),-c);
}
static void block(Var& v){
    int n=num(1,450),m=num(1,3);bool full=num(0,1)==1;
    vector<mpz_class> H(n*n);
    arb_mat_t A,L;arb_mat_init(A,n,n);arb_mat_init(L,n,n);
    fmpz_t z;fmpz_init(z);
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        H[i*n+j]=big();H[j*n+i]=H[i*n+j];
        fmpz_set_mpz(z,H[i*n+j].get_mpz_t());
        arb_set_fmpz(arb_mat_entry(A,i,j),z);arb_set_fmpz(arb_mat_entry(A,j,i),z);
    }
    int success=arb_mat_cho(L,A,224);
    arb_mat_clear(L);arb_mat_clear(A);fmpz_clear(z);
    check(success==1,"Gram not positive definite at 224 bits");
    if(!full)return;
    vector<mpz_class> row(n);mpz_class y;
    for(int it=0;it<m;it++){
        int len=num(1,comb[v.d+v.D/2][v.d]);
        vector<Col> C(len);
        vector<bool> used(v.size);
        for(auto& c:C){
            E a{};for(int j=0;j<v.d;j++)a[j]=num(0,v.D/2);
            check(deg(a)<=v.D/2,"degree exceeds limit");
            int k=number(a,v.d);
            check(!used[k],"duplicate column");used[k]=true;c.index=k;
            int nitem=num(1,min(n,32)),last=-1;
            for(int j=0;j<nitem;j++){
                int r=num(last+1,n-1);last=r;long u=small();
                c.coef.push_back({r,u});
            }
        }
        for(int i=0;i<len;i++){
            for(auto& u:row)u=0;
            for(auto [r,h]:C[i].coef)
                for(int j=0;j<n;j++)accumulate_product(row[j],H[r*n+j],h);
            for(int j=0;j<=i;j++){
                y=0;
                for(auto [s,u]:C[j].coef)accumulate_product(y,row[s],u);
                if(y!=0)v.add(v.power[C[i].index],v.power[C[j].index],y,i!=j);
            }
        }
    }
}
int main(int argc,char**argv){
    try{
        if(argc==2&&string(argv[1])=="--help"){cout<<"cheb < checked_v1_block_stream\n";return 0;}
        check(argc==1,"arguments");
        ios::sync_with_stdio(false);cin.tie(nullptr);
        for(int i=0;i<25;i++){
            comb[i][0]=1;
            for(int j=1;j<=min(i,7);j++)comb[i][j]=comb[i-1][j-1]+comb[i-1][j];
        }
        check(item()=="v1","version");int count=num(1,60),total=0;
        for(int c=0;c<count;c++){
            int n=num(2,4),d=num(0,16),k=num(1,240);
            check(d%2==0,"odd degree");Var v(n,d);
            for(int j=0;j<k;j++)block(v);
            v.write();total+=k;
        }
        string extra;check(!(cin>>extra)&&cin.eof(),"trailing data");
        cout<<"PASS "<<count<<' '<<total<<" 224\n";check(bool(cout),"write");return 0;
    }catch(const exception& e){cerr<<"FAIL "<<e.what()<<"\n";return 1;}
}
