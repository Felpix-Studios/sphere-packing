#pragma once
#include "Common.hpp"
#include <yyjson.h>
#include <zstd.h>
#include <chrono>
#include <memory>
#include <sstream>
#include <functional>
#include <utility>
#include <cmath>
namespace d4 {
using std::to_string;
using std::pair;
using std::map;
using std::set;
using J=yyjson_val*;
inline const Z unit192=Z(1)<<192;
inline double elapsed(){
    static auto start=std::chrono::steady_clock::now();
    return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
}
template<typename... T> void trace(T&&... args){
    cout<<elapsed();((cout<<" "<<std::forward<T>(args)),...);cout<<std::endl;
}
inline string readbytes(const fs::path& file,size_t cap=30000000){
    size_t n=fs::file_size(file);need(n>0&&n<cap,"file size: "+file.string());
    std::ifstream f(file,std::ios::binary);string raw(n,'\0');
    f.read(raw.data(),n);
    need(bool(f)&&f.peek()==std::char_traits<char>::eof(),"incomplete or changed file");
    if(file.extension()!=".zst")return raw;
    need(ZSTD_findFrameCompressedSize(raw.data(),n)==n,"bad or multiple zstd frames");
    string data(90000000,'\0');
    const size_t got=ZSTD_decompress(data.data(),data.size(),raw.data(),n);
    need(!ZSTD_isError(got)&&got>0&&got<data.size(),"invalid zstd length");
    data.resize(got);return data;
}
inline string str(J v){
    need(v&&yyjson_is_str(v),"JSON string expected");
    string s(yyjson_get_str(v),yyjson_get_len(v));need(s.find('\0')==string::npos,"embedded NUL");
    return s;
}
inline string rawInt(J v){
    need(v&&yyjson_is_raw(v),"JSON integer expected");
    return string(yyjson_get_raw(v),yyjson_get_len(v));
}
inline int num(J v,int lo,int hi){return integer(rawInt(v),lo,hi);}
inline Z znum(J v,int bits=420){
    Z a=bigInt(rawInt(v),135);
    need(mpz_sizeinbase(a.get_mpz_t(),2)<=size_t(bits),"integer bit count");return a;
}
inline Q qnum(J v){auto s=str(v);need(s.size()<=512,"overlong rational");return rational(s);}
inline J field(J v,const string& key){
    need(yyjson_is_obj(v),"object expected at "+key);
    J e=yyjson_obj_getn(v,key.data(),key.size());need(e,"missing "+key);return e;
}
inline void shape(J v,const set<string>& keys){
    need(keys.size()==yyjson_obj_size(v),"object key count");for(auto& k:keys)field(v,k);
}
inline void fields(J v,int depth=0){
    need(depth<=18,"JSON depth");size_t i,n;J key,item;
    if(yyjson_is_obj(v)){
        set<string> seen;
        yyjson_obj_foreach(v,i,n,key,item){
            need(seen.insert(str(key)).second,"duplicate key");
            fields(item,depth+1);
        }
    }else if(yyjson_is_arr(v)){
        yyjson_arr_foreach(v,i,n,item){fields(item,depth+1);}
    }else need(yyjson_is_str(v)||yyjson_is_raw(v),"unsupported JSON primitive");
}
inline vector<J> items(J v,int first,int last=-1){
    int k=static_cast<int>(yyjson_arr_size(v));
    need(yyjson_is_arr(v)&&k>=first&&k<=(last<0?first:last),"array width");
    vector<J> out;out.reserve(k);
    J item;size_t i,n;yyjson_arr_foreach(v,i,n,item){out.push_back(item);}
    return out;
}
inline vector<Q> qs(J a,int n){
    vector<Q> x;for(auto v:items(a,n))x.push_back(qnum(v));return x;
}
struct Json{
    std::unique_ptr<yyjson_doc,decltype(&yyjson_doc_free)> doc;
    explicit Json(const string& s):doc(yyjson_read(s.data(),s.size(),YYJSON_READ_NUMBER_AS_RAW),yyjson_doc_free){
        need(doc!=nullptr,"invalid JSON");fields(root());
    }
    explicit Json(const fs::path& f):Json(readbytes(f)){}
    J root() const {return yyjson_doc_get_root(doc.get());}
    J operator[](const string& name)const{return field(root(),name);}
};
inline Q capFor(int j){
    need(j>=0&&j<=2,"payload number");
    return j==0?rat(50641,100000):j==1?rat(257423,500000):rat(3,4);
}
struct Files {
    int j;Q cap;
    fs::path jobs,lo,qu;
    Json lower,zt,face,sos;
    J low;
    Files(const fs::path& root,int k):j(k),cap(capFor(k)),jobs(root),
      lo(root/(k==0?"s2al4":k==1?"s2cl3":"s2tdl2")),
      qu(root/(k==0?"s2aq4":k==1?"s2cq3":"s2tdq2")),
      lower(lo/(k==2?"direct.json":"low.json")),zt(qu/"Z.json"),
      face(qu/"face.json"),sos(qu/(k==2?"S4-2.json.zst":"S4-3.json.zst")),
      low(k==2?field(lower["whole"],"lower"):lower.root()){
        if(k==2){
            shape(lower.root(),{"kind","factor","whole"});
            need(str(lower["kind"])=="direct-v1"&&num(lower["factor"],3,3)==3,"tilt");
            shape(lower["whole"],{"version","degree","charge","lower","alpha"});
            need(str(field(lower["whole"],"version"))=="whole-v1","whole header");
            num(field(lower["whole"],"degree"),6,6);num(field(lower["whole"],"charge"),7,7);
            shape(low,{"version","shift","gram","r","v","u","base","mixed"});
        }else shape(low,{"version","shift","gram","r","v","u","base","mixed","tensor"});
        need(str(field(low,"version"))==(k==2?"Bern16-1":"AX16-1"),"lower header");
        num(field(low,"shift"),192,192);
        shape(zt.root(),{"kind","shift","grams"});
        need(str(zt["kind"])=="K4-degree16-v1","pair header");num(zt["shift"],192,192);
        shape(face.root(),{"degree","scale","h"});num(face["degree"],14,14);num(face["scale"],192,192);
        shape(sos.root(),{"kind","scale","bscale","basis","grams"});
        need(str(sos["kind"])=="S4-v1","S4 header");num(sos["scale"],192,192);num(sos["bscale"],56,56);
    }
};
} // namespace d4
