// Consumer test of frontier_api.hpp: links bin/libd4graph.a and common/ only, calls frontier_audit() and prints
// json.dumps(value, indent=2) + newline, which must equal the shipped frontier.json (step 7).
#include <iostream>

#include "frontier_api.hpp"
#include "pyerr.hpp"

int main() {
    try {
        std::cout << js::dump_indent2(d4g::frontier_audit()) << "\n";
        return 0;
    } catch (const py::Exception& e) {
        std::cerr << e.type_name() << ": " << e.what() << "\n";
        return 1;
    }
}
