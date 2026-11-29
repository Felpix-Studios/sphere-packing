#include "paths.hpp"

#include "pyerr.hpp"
#include "util.hpp"

namespace d4g {

const Paths& paths() {
    static Paths p = [] {
        Paths r;
        std::string dir = util::self_exe_dir();
        while (!util::is_dir(util::join(dir, "verify/graph"))) {
            std::string up = util::parent(dir);
            if (up == dir) throw py::RuntimeError("package root (a folder with verify/graph) not found above the binary");
            dir = up;
        }
        r.pkg = dir;
        r.graph = util::join(dir, "verify/graph");
        r.work = util::join(r.graph, "work");
        r.G = util::join(r.work, "active/g-a74ebb3957e4");
        r.G4 = util::join(r.G, "D4");
        r.prior = util::join(r.work, "completed/2026-11-25-checkpoint8-verification");
        r.tree = util::join(r.prior, "input");
        r.cont = util::join(r.tree, "continuation_20261124/D4");
        r.base = util::join(r.tree, "optimization_20261124/D4");
        r.fresh = util::join(r.prior, "d4/fresh");
        r.slack = util::join(r.work, "completed/2026-11-24-optimization-audit/d4resume/proof");
        return r;
    }();
    return p;
}

}  // namespace d4g
