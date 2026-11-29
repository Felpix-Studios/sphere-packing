// C++ port of verify/controls/t_domain_controls.py: three-shell T domain controls, per target shell:
//   (a) lemma: tail `target` positive (earlier tails very negative) -> rejected by the lemma,
//       naming shell `target`;
//   (b) T loop: every tail -1/1000 except tail `target` = -1/10^6 -> the lemma passes and the T
//       loop itself must reject, naming that shell;
//   (c) omission: the same input through a T loop that skips shell `target` is accepted, and on
//       the all -1/1000 input the skipping loop's record is rejected by the stage consumer.
// Python makes the skipping loop by rewriting the checker source; here it is the T function's
// test-only skip_shell option, the same loop with one shell left out.
//   t_domain_controls OUT.json [--dims 5 6]
#include <algorithm>

#include "../common/cli.hpp"
#include "../replay/dims_controls.hpp"
#include "../replay/stages.hpp"

using js::Value;
using py::Q;

static void need(bool c, const std::string& m) {
    if (!c) throw cli::SystemExit("CONTROL FAILED: " + m);
}

static std::vector<py::Block> blocks(const std::vector<long>& degs, size_t j, const Q& value) {
    std::vector<py::Block> out;
    for (long d : degs) {
        py::Block b;
        for (long k = 0; k <= d; k++) b.push_back(py::Matrix(d + 1 - k, std::vector<Q>(d + 1 - k, Q(0L))));
        out.push_back(b);
    }
    out[j][0][0][0] = value;
    return out;
}

static std::vector<py::Block> tails(const std::vector<long>& degs, const std::vector<Q>& values) {
    auto out = blocks(degs, values.size() - 1, values.back());
    for (size_t j = 0; j + 1 < values.size(); j++) out[j][0][0][0] = values[j] - values[j + 1];
    return out;
}

static std::string rejected(const std::function<void()>& call) {
    try {
        call();
    } catch (const py::ValueError& e) { return e.what(); } catch (const py::AssertionError& e) {
        return std::string(e.what()).empty() ? std::string("AssertionError") : std::string(e.what());
    }
    return "";
}

static Value dimension(long dim) {
    std::string cert = util::join(cli::package_root(), "data/D" + std::to_string(dim) + "/D" + std::to_string(dim) + "_BONF_R8_5_2BLK.json");
    Value data = js::parse(util::read_file(cert));
    std::vector<Q> shells;
    for (const auto& x : data.at("shells").arr) shells.push_back(cli::fraction(x));
    std::vector<long> degs;
    for (const auto& d : data.at("degs").arr) degs.push_back(d.as_i64());
    Q rho = cli::fraction(data.at("R_sq"));
    dimsc::Stage V = dimsc::stage(dim);
    V.init();
    py::Arb R2 = V.frac_to_arb(rho);
    size_t n = shells.size();
    auto T = [&](const std::vector<py::Block>& Bs, long skip) {
        py::Arb R = R2.sqrt();
        return V.condition_T_options(R, R2, shells, degs, Bs, skip, dimsc::Lemma::kReal, nullptr);
    };
    auto base = tails(degs, std::vector<Q>(n, Q(-1L, 1000L)));
    Value full = T(base, -1);
    stages::validate_T_stage(full, data);
    need(full.at("polynomial_lemma_guard").at("validated").b, "guard validated on the base input");
    Value rows = Value::array();
    for (size_t target = 0; target < n; target++) {
        std::vector<Q> mv;
        for (size_t j = 0; j < n; j++) mv.push_back(j < target ? Q(-100L) : j == target ? Q(1L) : Q(-1L, 1000L));
        auto mixed = tails(degs, mv);
        std::string lemma = rejected([&] { T(mixed, -1); });
        need(!lemma.empty() && lemma.find("rejected shell" + std::to_string(target) + ":") != std::string::npos,
             "(a) lemma names shell " + std::to_string(target) + ": " + lemma);
        std::vector<Q> tv;
        for (size_t j = 0; j < n; j++) tv.push_back(j == target ? Q(-1L, 1000000L) : Q(-1L, 1000L));
        auto tight = tails(degs, tv);
        std::string loop = rejected([&] { T(tight, -1); });
        need(!loop.empty() && loop.rfind("Condition (T_" + std::to_string(target) + ") FAILED", 0) == 0,
             "(b) T loop rejects shell " + std::to_string(target) + ": " + loop);
        Value skipped = T(tight, (long)target);
        need(skipped.at("passed").b, "(c) skipping loop accepts the tight input");
        Value partial = T(base, (long)target);
        std::string consumer = rejected([&] { stages::validate_T_stage(partial, data); });
        need(!consumer.empty(), "(c) stage consumer accepted a record without shell " + std::to_string(target));
        Value row = Value::object();
        row.set("target_shell", Value::integer((long)target));
        row.set("a_lemma_rejection", Value::str(lemma.substr(0, 120)));
        row.set("b_T_loop_rejection", Value::str(loop.substr(0, 120)));
        row.set("c_skipping_loop_accepts_tight_input", Value::boolean(true));
        row.set("c_skipped_record_rejected_by_stage_consumer", Value::boolean(true));
        rows.push(row);
    }
    Value out = Value::object();
    out.set("dimension", Value::integer(dim));
    out.set("base_T_boxes", full.at("total_boxes"));
    out.set("targets", rows);
    return out;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        const char* usage = "usage: t_domain_controls OUT.json [--dims 5 6]";
        std::vector<long> dims = {5, 6};
        if (argc > 2) {
            if (std::string(argv[2]) != "--dims" || argc < 4) throw cli::SystemExit(usage);
            dims.clear();
            for (int i = 3; i < argc; i++) {
                std::string a = argv[i];
                if (a != "5" && a != "6") throw cli::SystemExit(usage);
                long d = std::atol(argv[i]);
                if (std::find(dims.begin(), dims.end(), d) != dims.end()) throw cli::SystemExit(usage);
                dims.push_back(d);
            }
            std::sort(dims.begin(), dims.end());
        }
        if (cli::optimized_build() || argc < 2) throw cli::SystemExit(usage);
        Value result = Value::object();
        result.set("status", Value::str("PASS"));
        Value dt = Value::array();
        for (long d : dims) dt.push(Value::integer(d));
        result.set("dimensions_tested", dt);
        Value ds = Value::array();
        for (long d : dims) ds.push(dimension(d));
        result.set("dimensions", ds);
        util::write_file(argv[1], js::dump_indent2(result) + "\n");
        std::cout << js::dump_indent2(result) << std::endl;
        std::string list;
        for (size_t i = 0; i < dims.size(); i++) list += (i ? ", " : "") + std::to_string(dims[i]);
        std::cout << "T DOMAIN CONTROLS: PASS (dimensions " << list << ")" << std::endl;
        return 0;
    });
}
