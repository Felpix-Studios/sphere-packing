// verify/assemble.py: usage assemble OUT_DIR [--data DATA_DIR] [--write-recorded]
#include "assemble.hpp"
#include "d4common.hpp"
#include "d4main.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return d4::assemble::main_assemble(argc, argv, d4::package_root());
    });
}
