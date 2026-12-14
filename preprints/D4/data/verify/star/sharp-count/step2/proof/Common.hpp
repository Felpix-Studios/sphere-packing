#pragma once
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <flint/fmpq.h>
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace d4 {
namespace fs = std::filesystem;
using Q=mpq_class;
using Z=mpz_class;
using std::string;
using std::vector;
using std::array;
using std::cout;
constexpr slong PREC=224;
inline void need(bool b,const string& message){if(!b) throw std::runtime_error(message);}
inline string word(std::istream& f,size_t n=20000){
    string x;need(bool(f>>x)&&x.size()<=n,"missing or oversized field");return x;
}
inline void end(std::istream& f){
    string x;need(!(f>>x)&&f.eof()&&!f.bad(),"trailing fields or bad file");
}
inline int integer(const string& x,int low,int high){
    int i=0;auto [p,ec]=std::from_chars(x.data(),x.data()+x.size(),i);
    need(ec==std::errc{}&&p==x.data()+x.size()&&x==std::to_string(i)&&low<=i&&i<=high,"integer or range");
    return i;
}
inline Z bigInt(const string& x,size_t bound=20000){
    need(!x.empty()&&x.size()<=bound,"integer length");
    size_t first=x[0]=='-';
    need(x.size()>first&&x.find_first_not_of("0123456789",first)==string::npos,"nonintegral coefficient");
    Z z(x,10);need(z.get_str()==x,"integer spelling");return z;
}
inline Q rational(const string& x){
    need(!x.empty()&&x.size()<=20000&&x.find_first_not_of("-/0123456789")==string::npos,"rational digits");
    Q t;need(t.set_str(x,10)==0&&t.get_den()>0,"denominator");
    t.canonicalize();need(t.get_str()==x,"noncanonical rational");return t;
}
inline Q rat(long a, long b){
    need(b>0,"bad divisor");Q t{Z(a),Z(b)};t.canonicalize();return t;
}
inline Q rat(const Z& a,const Z& b){
    need(b>0,"bad denominator");Q t(a,b);t.canonicalize();return t;
}
inline long binom(int a,int b){
    need(0<=a&&a<=32,"binomial range");if(b<0||b>a)return 0;
    long u=1;for(int i=1;i<=b;++i)u=u*(a+1-i)/i;return u;
}
struct Ball {
    arb_t x;
    Ball(long n=0){arb_init(x);arb_set_si(x,n);}
    Ball(const Q& t){
        arb_init(x);fmpq_t a;fmpq_init(a);fmpq_set_mpq(a,t.get_mpq_t());
        arb_set_fmpq(x,a,PREC);fmpq_clear(a);
        need(arb_is_finite(x),"nonfinite number");
    }
    Ball(const Ball& b){arb_init(x);arb_set(x,b.x);}
    Ball& operator=(const Ball& b){arb_set(x,b.x);return *this;}
    ~Ball(){arb_clear(x);}
};
inline Ball operator+(const Ball& u,const Ball& v){Ball b;arb_add(b.x,u.x,v.x,PREC);return b;}
inline Ball operator-(const Ball& u,const Ball& v){Ball b;arb_sub(b.x,u.x,v.x,PREC);return b;}
inline Ball operator*(const Ball& u,const Ball& v){Ball b;arb_mul(b.x,u.x,v.x,PREC);return b;}
inline Ball operator/(const Ball& u,const Ball& v){
    need(arb_is_positive(v.x),"nonpositive divisor");Ball b;arb_div(b.x,u.x,v.x,PREC);return b;
}
inline bool operator<(const Ball& u,const Ball& v){return arb_lt(u.x,v.x);}
inline Ball root(const Ball& u,int d){
    need(arb_is_nonnegative(u.x)&&d>0,"root argument");Ball b;arb_root_ui(b.x,u.x,d,PREC);return b;
}
inline Ball val(long a,long b){return Ball(rat(a,b));}
inline Ball sq(const Ball& a){Ball b;arb_sqr(b.x,a.x,PREC);return b;}
inline Ball cube(const Ball& a){return sq(a)*a;}
inline std::ostream& operator<<(std::ostream& s,const Ball& b){
    auto p=arb_get_str(b.x,24,0);s<<p;flint_free(p);return s;
}
} // namespace d4
