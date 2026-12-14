// A second implementation of the polynomial certificate verifier.
// No earlier program, derived table, budget, correction, log, or search file
// supplies a proof input. The optional second path tests agreement only.
#include "Audit.hpp"
int main(int argc,char** argv){
    using namespace d4;
    try{
        flint_set_num_threads(1);
        need(argc==2||argc==3,"audit JOBS [PREVIOUS_REPLAY]");
        trace("C++ proof replay",argc==2?"standalone":"cross-check");
        audit(argv[1],argc==3?fs::path(argv[2]):fs::path());
        return 0;
    }catch(const std::exception& e){std::cerr<<"REJECT "<<e.what()<<"\n";return 1;}
}
