#include "d4main.hpp"

#include <exception>
#include <iostream>

#include "arbx.hpp"
#include "d4common.hpp"
#include "pyerr.hpp"
#include "pynum.hpp"

namespace d4 {

int guarded_main(const std::function<int()>& body) {
    try {
        int code = body();
        std::cout.flush();
        return code;
    } catch (const SystemExit& e) {
        std::cout.flush();
        return e.code;
    } catch (const py::Exception& e) {
        std::cout.flush();
        std::cerr << "Traceback (most recent call last):\n" << e.type_name() << ": " << e.what() << std::endl;
        return 1;
    } catch (const std::exception& e) {
        std::cout.flush();
        std::cerr << "Traceback (most recent call last):\nException: " << e.what() << std::endl;
        return 1;
    }
}

void init_environment(bool set_prec_200) {
    require_ieee_environment();
    py::ctx.prec = set_prec_200 ? 200 : 53;
}

}  // namespace d4
