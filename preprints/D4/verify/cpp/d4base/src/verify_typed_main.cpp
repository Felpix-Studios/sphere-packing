// verify/truncated_cell/verify_typed.py: usage verify_typed CERT.json VECTORS OUT.json
#include "d4main.hpp"
#include "typed.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return d4::typed::main_verify_typed(argc, argv);
    });
}
