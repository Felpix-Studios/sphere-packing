// Standalone exact RUP checker. Deletion lines are safely ignored: retaining
// already proved clauses can only make reverse unit propagation stronger.
// No SAT search, floating point, learned clauses, or external SAT library.
#ifdef NDEBUG
#error "Assertions must remain enabled in the proof checker"
#endif
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Checker {
  int n; vector<vector<int>> clauses,watch; vector<int> units,trail;
  vector<signed char> value; size_t cursor=0; bool base_empty=false;
  Checker(int count):n(count),watch(2*count+2),value(count+1,0){}
  int index(int lit) const {return lit>0?2*lit:2*(-lit)+1;}
  int val(int lit) const {return lit>0?value[lit]:-value[-lit];}
  bool enqueue(int lit) {
    assert(lit && abs(lit)<=n);
    if(val(lit)<0)return false;
    if(!val(lit)){value[abs(lit)]=lit>0?1:-1;trail.push_back(lit);}
    return true;
  }
  void reset(){for(int lit:trail)value[abs(lit)]=0;trail.clear();cursor=0;}
  void add(vector<int> row) {
    for(int lit:row)assert(lit && abs(lit)<=n);
    sort(row.begin(),row.end());row.erase(unique(row.begin(),row.end()),row.end());
    if(row.empty()){base_empty=true;return;}
    if(row.size()==1){units.push_back(row[0]);return;}
    int id=clauses.size();clauses.push_back(move(row));
    watch[index(clauses[id][0])].push_back(id);
    watch[index(clauses[id][1])].push_back(id);
  }
  bool propagate(){
    while(cursor<trail.size()){
      int false_lit=-trail[cursor++];auto &list=watch[index(false_lit)];
      size_t read=0,write=0;
      while(read<list.size()){
        int id=list[read++];auto &c=clauses[id];
        if(c[0]==false_lit)swap(c[0],c[1]);
        assert(c[1]==false_lit);
        if(val(c[0])>0){list[write++]=id;continue;}
        size_t k=2;while(k<c.size()&&val(c[k])<0)++k;
        if(k<c.size()){
          swap(c[1],c[k]);watch[index(c[1])].push_back(id);
        }else{
          list[write++]=id;
          if(!enqueue(c[0])){
            while(read<list.size())list[write++]=list[read++];
            list.resize(write);return false;
          }
        }
      }
      list.resize(write);
    }
    return true;
  }
  bool rup(const vector<int>&row){
    reset();if(base_empty)return true;
    for(int lit:units)if(!enqueue(lit))return true;
    for(int lit:row)if(!enqueue(-lit))return true;
    return !propagate();
  }
};
int main(int argc,char**argv){
  if(argc!=3){cerr<<"usage: rup_check formula.cnf proof.drup\n";return 2;}
  ifstream f(argv[1]),p(argv[2]);if(!f||!p){cerr<<"input unavailable\n";return 2;}
  string line;int n=0,m=0;bool header=false;
  vector<vector<int>> input;vector<int> pending;
  while(getline(f,line)){
    if(line.empty()||line[0]=='c')continue;
    if(line[0]=='p'){
      if(header){cerr<<"repeated header\n";return 2;}
      string a,b;istringstream s(line);s>>a>>b>>n>>m;
      if(a!="p"||b!="cnf"||n<0||m<0){cerr<<"bad header\n";return 2;}
      header=true;continue;
    }
    istringstream s(line);int lit;
    while(s>>lit){if(lit)pending.push_back(lit);else{input.push_back(pending);pending.clear();}}
  }
  if(!header||!pending.empty()||(int)input.size()!=m){cerr<<"bad formula counts\n";return 2;}
  Checker c(n);for(auto &row:input)c.add(row);
  long long additions=0,deletions=0,lines=0;bool empty=false;
  while(getline(p,line)){
    ++lines;if(line.empty()||line[0]=='c')continue;
    if(line[0]=='d'){++deletions;continue;}
    if(empty){cerr<<"addition after empty clause\n";return 2;}
    istringstream s(line);int lit;vector<int> row;bool terminated=false;
    while(s>>lit){if(lit==0){terminated=true;break;}if(abs(lit)>n){cerr<<"unknown variable\n";return 2;}row.push_back(lit);}
    if(!terminated){cerr<<"unterminated proof row\n";return 2;}
    if(!c.rup(row)){cerr<<"RUP FAIL line "<<lines<<"\n";return 1;}
    c.reset();c.add(row);++additions;if(row.empty())empty=true;
  }
  if(!empty){cerr<<"no proved empty clause\n";return 1;}
  cout<<"RUP PASS vars="<<n<<" original="<<m<<" additions="<<additions<<" ignored_deletions="<<deletions<<"\n";
}
