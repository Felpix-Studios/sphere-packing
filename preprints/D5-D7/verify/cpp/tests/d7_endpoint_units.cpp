// Differential test of the helper functions inside the C++ endpoint (D7/endpoint_d7.cpp) against the
// results of the Python endpoint checker that earlier versions of the package shipped.
// The endpoint source is included here with its main renamed, so the release binary carries no test mode.
// Usage: d7_endpoint_units CASES.jsonl  (tests/data/d7_endpoint_cases.jsonl, recorded from that checker)
#define main d7_endpoint_release_main
#include "../D7/endpoint_d7.cpp"
#undef main

#include <fstream>

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: d7_endpoint_units CASES.jsonl\n"; return 2; }
    std::ifstream in(argv[1]);
    std::string line;
    long checked = 0, bad = 0;
    std::map<std::string, long> per, per_bad;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        js::Value row = js::parse(line);
        const std::string& fn = row.at("fn").as_str();
        const js::Value& a = row.at("args");
        js::Value got;
        try {
            if (fn == "charpoly_nonneg") {
                std::vector<std::vector<Q>> M;
                for (const auto& r : a.at(0L).arr) {
                    std::vector<Q> rr;
                    for (const auto& x : r.arr) rr.push_back(Q::parse(x.as_str()));
                    M.push_back(rr);
                }
                got = js::Value::boolean(charpoly_nonneg(M));
            } else if (fn == "amax") {
                got = js::Value::str(amax(Q::parse(a.at(0L).as_str()), Q::parse(a.at(1L).as_str())).str());
            } else if (fn == "check_grid") {
                std::map<long, Cell> iv;
                const js::Value& d = a.at(0L);
                for (size_t i = 0; i < d.keys.size(); i++) iv.emplace(std::stol(d.keys[i]), Cell{Q::parse(d.vals[i].at(0L).as_str()), Q::parse(d.vals[i].at(1L).as_str())});
                js::Value res = js::Value::array();
                try {
                    Q top = check_grid(iv, Q::parse(a.at(1L).as_str()), a.at(2L).as_i64(), "grid");
                    res.push(js::Value::str("ok"));
                    res.push(js::Value::str(top.str()));
                } catch (const cli::SystemExit& e) {
                    res.push(js::Value::str("fail"));
                    res.push(js::Value::str(e.what()));
                }
                got = res;
            } else {
                throw py::RuntimeError("unknown function " + fn);
            }
        } catch (const py::Exception& e) {
            got = js::Value::str(std::string("error:") + e.type_name() + ":" + e.what());
        }
        checked++;
        per[fn]++;
        if (!js::equal(got, row.at("out"))) {
            bad++;
            per_bad[fn]++;
            if (bad <= 10) std::cerr << "MISMATCH " << fn << " " << js::dump(a).substr(0, 300) << "\n got " << js::dump(got) << "\n want " << js::dump(row.at("out")) << "\n";
        }
    }
    for (const auto& [f, n] : per) std::cout << "  " << f << ": " << n << " cases, " << per_bad[f] << " mismatches\n";
    std::cout << "D7 ENDPOINT UNITS: " << (bad ? "FAIL" : "PASS") << " (" << checked << " cases, " << bad << " mismatches)" << std::endl;
    return bad ? 1 : 0;
}
