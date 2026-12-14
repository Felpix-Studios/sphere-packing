// Terminal scalar check. Inputs come from the full polynomial replay.
#include "Grid.hpp"
namespace d4 {
template<size_t n> void line(std::istream& f,const string& name,array<Q,n>& a){
    need(word(f,40)==name,"budget label");
    for(auto& x:a)x=rational(word(f));
}
void join(std::istream& gridfile,std::istream& budgets){
    auto groups=grid(gridfile);
    need(word(budgets,40)=="D4-BOUNDS-v1"&&word(budgets,4)=="224","budget header");
    Mark a,b;Mass m;
    line(budgets,"I",a);line(budgets,"II",b);line(budgets,"mass",m);end(budgets);
    count78();
    marked(a,0);marked(b,1);dispersion(m);
    cells(groups);
    cout<<"PASS_ASSEMBLY requires=polynomial_replays_and_written_lemmas\n";
}
}
int main(int argc,char** argv){
    try{
        d4::need(argc==3,"strict GRID BUDGETS");
        std::ifstream a(argv[1]),b(argv[2]);
        d4::need(bool(a)&&bool(b),"input files");
        d4::join(a,b);return 0;
    }catch(const std::exception& e){std::cerr<<"REJECT "<<e.what()<<"\n";return 1;}
}
