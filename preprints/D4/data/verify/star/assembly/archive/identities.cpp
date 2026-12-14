#include "Identities.hpp"
int main(int argc,char** argv){
    try{
        d4::need(argc==4,"usage: identities ARCHIVE FRAMES EXPORTS");
        exact::verify(argv[1],argv[2],argv[3]);return 0;
    }catch(const std::exception& e){std::cerr<<"FAIL exact "<<e.what()<<'\n';return 1;}
}
