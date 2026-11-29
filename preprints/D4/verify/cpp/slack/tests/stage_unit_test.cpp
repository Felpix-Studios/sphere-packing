// Unit test (golden file tests/golden/stage_units.txt, made by the Python producer code): specialized corners (tensor digests), local thresholds, the sealed T checker and
// prove_pair_band on the model of the stages. Prints the same CASE lines as the Python oracle.
//   stage_unit_test [PKG_ROOT] [all|checker|pairs]
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "layers.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "util.hpp"

using namespace d4s;
using py::Q;

static void line(const std::string& name, const std::string& text) { std::cout << "CASE " << name << " " << text << std::endl; }

static std::string failed_text(const std::vector<FailedBox>& failed) {
    js::Value a = js::Value::array();
    for (const FailedBox& box : failed) {
        js::Value b = js::Value::array();
        for (const auto& p : box) b.push(jpair(p.first, p.second));
        a.push(b);
    }
    return js::dump(a);
}

static std::string counts_text() {
    const tcheck::Counts& c = rounding_counts();
    std::string s = "boxes=" + std::to_string(c.boxes) + " gram_drops=" + std::to_string(c.gram_drops);
    if (c.splits) s += " splits=" + std::to_string(c.splits);
    return s;
}

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc > 1) set_package_root(argv[1]);
        const std::string mode = argc > 2 ? argv[2] : "all";
        SignContext context = parent_context();
        Prepared& prepared = *context.prepared;
        Model& model = *prepared.model;
        const Q& paid = context.paid_total;
        js::Value staged = checked("sign-5746/contact-1");
        Q extra = fr_of(staged.at("layer").at("extra"));
        if (mode == "all" || mode == "checker") {
            std::vector<Case> cases = cases_for(prepared, 3);
            const std::array<Q, 3>& factors = prepared.weights.at(NEAR_KEY);
            for (size_t ci = 0; ci < cases.size(); ci++) {
                const Case& c = cases[ci];
                for (long mult : {1L, 2L, 30L, 1000L}) {
                    Q gain = paid + extra * Q(mult);
                    LocalThreshold lt = local_threshold(model, prepared.floors, NEAR_KEY, prepared.tables, gain, c.kept, &factors);
                    for (size_t ki = 0; ki < c.corners.corners.size(); ki++) {
                        if (ki > 1 && mult > 2) continue;
                        const auto& corner = c.corners.corners[ki];
                        std::string bytes(reinterpret_cast<const char*>(corner.second.data()), corner.second.size() * sizeof(double));
                        std::string digest = util::sha256_hex(bytes).substr(0, 16);
                        std::vector<FailedBox> failed;
                        rounding_counts() = tcheck::Counts();
                        std::string out;
                        try {
                            long boxes = run_t_checker(corner.second, c.corners.side, c.domain, lt.threshold, lt.on_box, 240000, &failed);
                            out = "OK " + std::to_string(boxes);
                        } catch (const d4::typed::Reject& e) {
                            out = std::string("REJECT ") + e.what();
                        } catch (const py::Exception& e) {
                            out = std::string("ERROR ") + e.type_name() + ": " + std::string(e.what()).substr(0, 100);
                            failed.clear();
                        }
                        line("T." + std::to_string(ci) + "." + std::to_string(mult) + "." + std::to_string(ki),
                             digest + " " + py::float_hex(lt.threshold) + " " + out + " failed=" + failed_text(failed) + " counts=" + counts_text() +
                                 " corner=" + js::dump(corner.first));
                    }
                }
            }
        }
        if (mode == "all" || mode == "pairs") {
            auto attempt = [&](const std::string& name, const std::function<js::Value()>& f) {
                try {
                    line(name, js::dump(f()));
                } catch (const d4::typed::Reject& e) {
                    line(name, std::string("REJECT ") + e.what());
                } catch (const py::Exception& e) {
                    line(name, std::string("ERROR ") + e.type_name() + ": " + std::string(e.what()).substr(0, 200));
                } catch (const d4::SystemExit&) {
                    line(name, "ERROR SystemExit");   // the message goes to stderr
                }
            };
            for (const Key2& key : PAIRS) {
                Q base = prepared.floors.pair.at(key);
                Q top = d4::typed::triple_dyadic_up(model.ec().amax(key[0], key[1]));
                std::vector<std::pair<Q, Q>> bands = {{Q(-1), Q(-1, 2)}, {Q(-1, 2), Q(0)}, {Q(0), Q(1, 4)}, {Q(3, 8), Q(15, 32)},
                                                      {Q(255, 512), top}, {Q(1, 2), Q(513, 1024)}, {Q(-1), top}, {Q(0), Q(1, 8)}};
                for (size_t bi = 0; bi < bands.size(); bi++)
                    for (const Q& e : {Q(1, 1000000000), Q(1, 100000000), Q(1, 10000000), Q(1, 1000000), Q(1, 100000), Q(3, 10000)}) {
                        Q hi = bands[bi].second < top ? bands[bi].second : top;
                        attempt("P." + key_str(key) + "." + std::to_string(bi) + "." + e.str(), [&] { return prove_pair_band(model, key, bands[bi].first, hi, base + e, 96000); });
                    }
            }
            Q a00 = model.ec().amax(0, 0), t00 = d4::typed::triple_dyadic_up(a00);
            attempt("P.empty", [&] { return prove_pair_band(model, {0, 0}, (a00 + t00) / Q(2), t00, prepared.floors.pair.at({0, 0}) + Q(1, 100000)); });
            attempt("P.bad_floor", [&] { return prove_pair_band(model, {0, 0}, Q(-1), Q(0), Q(0)); });
            attempt("P.bad_band", [&] { return prove_pair_band(model, {0, 0}, Q(1, 2), Q(1, 4), prepared.floors.pair.at({0, 0}) + Q(1, 100000)); });
        }
        return 0;
    });
}
