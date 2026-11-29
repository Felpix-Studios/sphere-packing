// verify/order_stat/verify_order_stat.py: usage verify_order_stat CERT.json [RECEIPT.json]
#include "d4main.hpp"
#include "order_stat.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return d4::os::main_verify_order_stat(argc, argv);
    });
}
