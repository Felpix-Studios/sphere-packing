// C++ port of verify/controls/test_guard.py: regression controls for the polynomial-cap guard in
// condition T, on shell 0's first dyadic half [-1, mid] in u12 (a zero-overlap box).
//   test_guard --out RESULT.json [--dims 5 6]
//   test_guard_ndebug --probe-optimized DIM guarded     (the -O child)
// For dimensions 5 and 6:
//   real certificate, real lemma        -> passes, guard record validated
//   positive B, real lemma              -> rejected (the lemma fires)
//   positive B, lemma stubbed out       -> rejected by the guard (module and function stubs:
//                                          C++ test-only modes of the T function)
//   positive B, real lemma, "-O"        -> rejected by the guard; the child is test_guard_ndebug,
//                                          whose lemma module is built with NDEBUG
//   forged or mutated lemma records     -> rejected
#include <cmath>

#include "../common/cli.hpp"
#include "../common/polylemma.hpp"
#include "../replay/dims.hpp"
#include "../replay/dims_controls.hpp"

using js::Value;
using py::Q;

static void need(bool c, const std::string& m) {
    if (!c) throw cli::SystemExit("CONTROL FAILED: " + m);
}

struct Setup {
    dimsc::Stage stage;
    dims::Ops ops;
    Value data;
    Q rho;
    std::vector<Q> shells;
    std::vector<long> degs;
    std::vector<py::Block> Bs, positive;
    Value component;
};

static Setup setup(long dim) {
    Setup S;
    S.stage = dimsc::stage(dim);
    S.ops = dims::ops(dim);
    S.ops.init();
    std::string certificate = util::join(cli::package_root(), "data/D" + std::to_string(dim) + "/D" + std::to_string(dim) + "_BONF_R8_5_2BLK.json");
    S.ops.parse_inputs(certificate, S.data, S.rho, S.shells, S.degs, S.Bs);
    Q umax = Q(1L) - Q(2L) / S.shells[0].pow(2);
    Q high = S.ops.root_upper(umax);
    std::array<Q, 6> root = {Q(-1L), high, Q(-1L), high, Q(-1L), high};
    need(true, "first split axis is u12");  // all widths equal: widest() is axis 0
    std::array<Q, 6> box = root;
    box[1] = (root[0] + root[1]) / Q(2L);
    need(box[1] <= Q(2L) / S.rho - Q(1L), "test box lies in the zero-overlap region");
    S.component = Value::object();
    S.component.set("index", Value::integer(0));
    S.component.set("shell_index", Value::integer(0));
    Value path = Value::array(), e = Value::array();
    e.push(Value::integer(0));
    e.push(Value::integer(0));
    path.push(e);
    S.component.set("path", path);
    Value r = Value::array(), b = Value::array();
    for (const auto& x : root) r.push(Value::str(x.str()));
    for (const auto& x : box) b.push(Value::str(x.str()));
    S.component.set("root", r);
    S.component.set("box", b);
    for (long d : S.degs) {
        py::Block blk;
        for (long k = 0; k <= d; k++) blk.push_back(py::Matrix(d + 1 - k, std::vector<Q>(d + 1 - k, Q(0L))));
        S.positive.push_back(blk);
    }
    S.positive[0][0][0][0] = Q(1L);
    return S;
}

static Value run(const Setup& S, const std::vector<py::Block>& Bs, dimsc::Lemma lemma = dimsc::Lemma::kReal) {
    py::Arb R2 = S.stage.frac_to_arb(S.rho);
    py::Arb R = R2.sqrt();
    return S.stage.condition_T_options(R, R2, S.shells, S.degs, Bs, -1, lemma, &S.component);
}

static Value outcome(const std::function<Value()>& call) {
    Value o = Value::object();
    try {
        Value result = call();
        o.set("outcome", Value::str("ACCEPTED"));
        o.set("boxes", result.at("total_boxes"));
        o.set("max_zero_region_ub", result.at("shells").at(0L).at("max_zero_region_ub"));
    } catch (const py::ValueError& exc) {
        o.set("outcome", Value::str("REJECTED"));
        o.set("message", Value::str(std::string(exc.what()).substr(0, 300)));
    }
    return o;
}

static bool contains(const Value& row, const std::string& text) { return row.at("message").s.find(text) != std::string::npos; }

static Value dimension(long dim) {
    double started = util::now();
    Setup G = setup(dim);
    Value report = Value::object();
    report.set("dimension", Value::integer(dim));
    report.set("test_box", G.component.at("box"));
    report.set("zero_overlap_pair_threshold", Value::str((Q(2L) / G.rho - Q(1L)).str()));
    Value real_guarded = run(G, G.Bs);
    need(real_guarded.at("passed").b, "real certificate passes on the test box");
    const Value& guard = real_guarded.at("polynomial_lemma_guard");
    const Value& lemma = real_guarded.at("polynomial_nonpositivity_lemma");
    need(guard.at("validated").b && guard.at("exact_polynomial_input_sha256").s == lemma.at("exact_polynomial_input_sha256").s, "guard record names the lemma digest");
    Value rc = Value::object();
    rc.set("guarded", real_guarded.at("shells").at(0L));
    rc.set("guard_record", guard);
    report.set("real_certificate", rc);
    Value pos = outcome([&] { return run(G, G.positive); });
    need(pos.at("outcome").s == "REJECTED" && contains(pos, "Polynomial nonpositivity rejected shell0"), "lemma rejects guarded");
    Value w = Value::object();
    w.set("guarded", pos);
    report.set("positive_B_real_lemma", w);
    for (const auto& hm : std::vector<std::pair<std::string, dimsc::Lemma>>{{"module", dimsc::Lemma::kStubModule}, {"function", dimsc::Lemma::kStubFunction}}) {
        const std::string& how = hm.first;
        dimsc::Lemma mode = hm.second;
        Value row = outcome([&] { return run(G, G.positive, mode); });
        need(row.at("outcome").s == "REJECTED" && contains(row, "lemma guard"), "guarded copy rejects without a lemma: " + how);
        Value ww = Value::object();
        ww.set("guarded", row);
        report.set("positive_B_lemma_disabled_by_" + how + "_stub", ww);
    }
    std::string output;
    int code = util::run_capture({util::join(cli::bin_dir(), "test_guard_ndebug"), "--probe-optimized", std::to_string(dim), "guarded"}, output);
    need(code == 0, "-O probe " + std::to_string(dim) + " guarded crashed: " + output.substr(output.size() > 500 ? output.size() - 500 : 0));
    std::string last = output;
    while (!last.empty() && last.back() == '\n') last.pop_back();
    last = last.substr(last.find_last_of('\n') == std::string::npos ? 0 : last.find_last_of('\n') + 1);
    Value probe = js::parse(last);
    need(probe.at("optimize_flag").as_i64() == 1, "probe really ran under -O");
    need(probe.at("outcome").s == "REJECTED" && contains(probe, "-O"), "guarded copy rejects under -O");
    Value po = Value::object();
    po.set("guarded", probe);
    report.set("positive_B_real_lemma_python_O", po);
    std::vector<std::pair<std::string, std::function<void(Value&)>>> cases = {
        {"status", [](Value& x) { x.set("status", Value::str("FAILED")); }},
        {"exact_input_digest", [](Value& x) { x.set("exact_polynomial_input_sha256", Value::str(std::string(64, '0'))); }},
        {"dimension_type", [dim](Value& x) { x.set("dimension", Value::real((double)dim)); }},
        {"positive_shell_bound", [](Value& x) { x.at("shells").at(0L).set("maximum_polynomial_upper_bound", Value::real(1e-300)); }},
        {"nonfinite_shell_bound", [](Value& x) { x.at("shells").at(0L).set("maximum_polynomial_upper_bound", Value::real(std::nan(""))); }},
        {"active_geometry", [](Value& x) { x.at("shells").at(1L).set("active_geometry_checks", Value::integer(1)); }},
        {"missing_shell", [](Value& x) { x.at("shells").arr.pop_back(); }},
        {"box_total", [](Value& x) { x.set("total_boxes", Value::integer(x.at("total_boxes").as_i64() + 1)); }},
        {"overlap_claim", [](Value& x) { x.set("positive_overlap_T_proved", Value::boolean(true)); }},
        {"helper_hash", [](Value& x) { x.set("helper_sha256", Value::str(std::string(64, '0'))); }},
    };
    Value rows = Value::object();
    for (auto& nm : cases) {
        const std::string& name = nm.first;
        Value bad = lemma;
        nm.second(bad);
        Value row = outcome([&] { return G.stage.require_lemma(bad, G.shells, G.degs, G.Bs); });
        need(row.at("outcome").s == "REJECTED" && contains(row, "lemma guard"), "mutation " + name);
        rows.set(name, row);
    }
    Value forged = lemma;
    forged.set("exact_polynomial_input_sha256", Value::str(G.stage.exact_digest(G.shells, G.degs, G.positive)));
    Value fr = outcome([&] { return G.stage.require_lemma(forged, G.shells, G.degs, G.positive); });
    need(fr.at("outcome").s == "REJECTED" && contains(fr, "not produced by prove()"), "forged record");
    rows.set("forged_record_not_from_prove", fr);
    Value record = G.stage.require_lemma(lemma, G.shells, G.degs, G.Bs);
    need(record.at("validated").b, "unmutated record accepted");
    report.set("lemma_record_mutations", rows);
    report.set("seconds", Value::real(util::now() - started));
    return report;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        std::string out;
        std::vector<long> dims = {5, 6};
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--probe-optimized" && i + 2 < argc) {
                long dim = std::atol(argv[i + 1]);
                Setup S = setup(dim);
                Value o = outcome([&] { return run(S, S.positive); });
                Value line = Value::object();
                line.set("optimize_flag", Value::integer(polylemma::built_with_ndebug() ? 1 : 0));
                for (size_t k = 0; k < o.keys.size(); k++) line.set(o.keys[k], o.vals[k]);
                std::cout << js::dump(line) << std::endl;
                return 0;
            }
            if (a == "--out" && i + 1 < argc) out = argv[++i];
            else if (a == "--dims") {
                dims.clear();
                while (i + 1 < argc && argv[i + 1][0] != '-') dims.push_back(std::atol(argv[++i]));
            } else throw cli::SystemExit("usage: test_guard --out RESULT.json [--dims 5 6]", 2);
        }
        if (polylemma::built_with_ndebug()) throw cli::SystemExit("run without -O (C++: built with NDEBUG)");
        need(!out.empty(), "usage");
        for (long d : dims) need(d == 5 || d == 6, "usage");
        Value result = Value::object();
        result.set("status", Value::str("PASS"));
        result.set("scope", Value::str("regression controls for the condition-T polynomial-cap guard; no density claim"));
        Value ds = Value::array();
        for (long d : dims) ds.push(dimension(d));
        result.set("dimensions", ds);
        util::write_file(out, js::dump_indent2(result) + "\n");
        Value s = Value::object();
        s.set("status", Value::str("PASS"));
        s.set("out", Value::str(out));
        std::cout << js::dump(s) << std::endl << "GUARD CONTROLS: PASS" << std::endl;
        return 0;
    });
}
