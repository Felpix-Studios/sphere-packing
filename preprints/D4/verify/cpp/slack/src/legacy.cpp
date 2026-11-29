// The copy of verify/assemble.py inside the source tree
// (work/d4/simplified-truncated-voronoi/package/verify/assemble.py), which assemble_fixed.py imports as
// `accepted`. It differs from the public assemble.py (ported in ../d4base) in four places: load_json is a
// plain json.loads(path.read_text()), check_log tests rstrip().endswith("exit 0"), typed_level and radial
// compare with Python == and do not check the certificate digest. The functions below follow this copy.
// In the stages the Python replaces `accepted.load_json` by reassemble_d4.relocate(accepted.load_json); the
// `relocate` flag selects that wrapper.
#include <iostream>

#include "assemble.hpp"
#include "d4common.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "util.hpp"

namespace d4s::legacy {

namespace {
// assemble.require: print "FAIL: msg", SystemExit(1)
void require(bool cond, const std::string& msg) {
    if (!cond) d4::fail(msg);
}

// same_file(recorded, expected): Path(recorded).resolve() == expected.resolve(), False on TypeError/OSError/ValueError
bool same_file(const js::Value* recorded, const std::string& expected) {
    if (!recorded || !recorded->is_str()) return false;
    if (recorded->s.find('\0') != std::string::npos) return false;
    return util::resolve(recorded->s) == util::resolve(expected);
}

const js::Value& get_or_null(const js::Value& obj, const char* key) {
    static const js::Value null_value;
    const js::Value* v = obj.get(key);
    return v ? *v : null_value;
}

Q fr(const js::Value& x, const std::string& what) {
    require((x.is_str() || x.is_int()) && !x.is_bool(), what + ": not a rational");
    try {
        return x.is_int() ? d4::fraction_of_int(x) : Q::parse(x.s);
    } catch (const py::ValueError&) {
        require(false, what + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    } catch (const py::ZeroDivisionError&) {
        require(false, what + ": cannot parse " + (x.is_str() ? d4::py_repr(x.s) : x.num));
    }
    return Q(0);
}

js::Value one_int(long long x) { return js::Value::integer(x); }
}  // namespace

js::Value load_json(const std::string& path, bool relocate) {
    require(util::exists(path), "missing " + path);
    js::Value d;
    try {
        d = js::parse(util::read_file(path));
    } catch (const py::ValueError&) {
        require(false, path + " is not JSON");
    }
    require(d.is_object(), path + " is not an object");
    if (relocate) {
        // reassemble_d4.relocate: rewrite the top-level "cert" and "candidate" strings
        const std::string prefix = "<repo>/";
        for (const char* key : {"cert", "candidate"}) {
            const js::Value* value = d.get(key);
            if (value && value->is_str() && value->s.compare(0, prefix.size(), prefix) == 0) {
                std::string rel = value->s.substr(prefix.size());
                std::vector<std::string> parts = pparts(rel);
                bool absolute = !rel.empty() && rel[0] == '/';
                bool dotdot = false;
                for (const std::string& p : parts) dotdot = dotdot || p == "..";
                if (absolute || dotdot) throw py::ValueError("unexpected receipt path");
                d.set(key, js::Value::str(pjoin(paths().root, rel)));
            }
        }
    }
    return d;
}

void check_log(const std::string& out, const std::string& name) {
    std::string path = util::join(out, "logs/" + name + ".log");
    require(util::exists(path), "missing log " + path);
    std::string text = util::read_file(path);
    // text.rstrip() removes trailing Unicode whitespace; the logs are ASCII
    size_t end = text.size();
    while (end > 0 && (text[end - 1] == ' ' || text[end - 1] == '\n' || text[end - 1] == '\t' || text[end - 1] == '\r' || text[end - 1] == '\f' ||
                       text[end - 1] == '\v' || text[end - 1] == '\x1c' || text[end - 1] == '\x1d' || text[end - 1] == '\x1e' || text[end - 1] == '\x1f'))
        end--;
    const std::string tail = "exit 0";
    require(end >= tail.size() && text.compare(end - tail.size(), tail.size(), tail) == 0, util::basename(path) + ": the checker did not exit 0");
}

Q typed_level(const std::string& out, const std::string& data, const std::string& fam, int a, long M, const Q& hi_outer, bool relocate) {
    const std::string stem = fam + "_a" + std::to_string(a);
    check_log(out, stem);
    const std::string receipt = "families/" + stem + ".verified.json";
    js::Value rec = load_json(util::join(out, receipt), relocate);
    const std::string cpath = util::join(data, "families/" + stem + "_0.cert.json");
    js::Value cert = load_json(cpath, relocate);
    require(js::equal(get_or_null(rec, "status"), js::Value::str("PASS")), receipt + ": status is not PASS");
    require(same_file(rec.get("cert"), cpath), receipt + ": receipt is for another certificate");
    require(js::equal(get_or_null(rec, "M"), one_int(M)) && js::equal(get_or_null(cert, "M"), one_int(M)), receipt + ": wrong number of points");
    const std::pair<const char*, std::vector<Q>> wants[2] = {{"lo", {Q(2), d4::assemble::R_N()}}, {"hi", {d4::assemble::R_N(), hi_outer}}};
    for (const auto& w : wants) {
        const std::pair<const js::Value*, std::string> srcs[2] = {{&rec, receipt}, {&cert, util::basename(cpath)}};
        for (const auto& s : srcs) {
            const js::Value& got = get_or_null(*s.first, w.first);
            bool ok = got.is_array();
            std::vector<Q> vals;
            if (ok)
                for (const js::Value& x : got.arr) vals.push_back(fr(x, s.second + " " + w.first));
            ok = ok && vals == w.second;
            require(ok, s.second + ": wrong type ranges (" + w.first + ")");
        }
    }
    require(js::equal(get_or_null(rec, "cls"), get_or_null(cert, "cls")), receipt + ": classes differ from the certificate");
    js::Value want = js::Value::array();
    js::Value pair = js::Value::array();
    pair.push(one_int(a));
    pair.push(one_int(M - a));
    want.push(pair);
    require(js::equal(get_or_null(rec, "vectors"), want), receipt + ": wrong count vector");
    return fr(get_or_null(rec, "level"), receipt + " level");
}

Radial radial(const std::string& out, const std::string& data, const std::string& name, bool theta_one, const Q& dmax,
              const std::vector<IntervalSpec>& intervals, bool relocate) {
    check_log(out, "order_stat_" + name);
    const std::string receipt = "order_stat/" + name + ".verified.json";
    js::Value rec = load_json(util::join(out, receipt), relocate);
    const std::string cpath = util::join(data, "order_stat/" + name + ".json");
    js::Value cert = load_json(cpath, relocate);
    require(js::equal(get_or_null(rec, "status"), js::Value::str("PASS")), name + ": status is not PASS");
    require(same_file(rec.get("cert"), cpath), name + ": receipt is for another certificate");
    for (const char* key : {"D", "r"})
        require(js::equal(get_or_null(rec, key), get_or_null(cert, key)), name + ": receipt field " + key + " differs from the certificate");
    js::Value one = js::Value::str("1");
    const js::Value* tv = cert.get("theta");
    Q theta = fr(tv ? *tv : one, name + " theta");
    Q t = fr(get_or_null(cert, "t"), name + " t");
    bool same = fr(get_or_null(rec, "theta"), name + " receipt theta") == theta;
    same = same && fr(get_or_null(rec, "t"), name + " receipt t") == t;
    same = same && fr(get_or_null(rec, "dmax"), name + " receipt dmax") == fr(get_or_null(cert, "dmax"), name + " dmax");
    require(same, name + ": receipt theta, t or dmax differs from the certificate");
    require(fr(get_or_null(cert, "dmax"), name + " dmax") == dmax, name + ": wrong dmax");
    require(theta_one ? (theta == Q(1)) : (Q(0) < theta && theta < Q(1)), name + ": wrong theta");
    const js::Value& cb = get_or_null(cert, "bounds");
    const js::Value& rb = get_or_null(rec, "bounds");
    require(cb.is_array() && rb.is_array() && cb.size() == rb.size() && rb.size() == intervals.size(), name + ": wrong number of radial bounds");
    Radial result{theta, t, {}};
    for (size_t i = 0; i < intervals.size(); i++) {
        const std::pair<const js::Value*, const char*> srcs[2] = {{&cb.arr[i], "certificate"}, {&rb.arr[i], "receipt"}};
        for (const auto& s : srcs) {
            require(s.first->is_object(), name + ": " + s.second + " bound " + std::to_string(i) + " is not an object");
            bool ok = fr(get_or_null(*s.first, "lo"), name) == intervals[i].lo;
            ok = ok && fr(get_or_null(*s.first, "hi"), name) == intervals[i].hi;
            const js::Value& al = get_or_null(*s.first, "alpha");
            ok = ok && js::equal(al, js::Value::str(intervals[i].alpha));
            require(ok, name + ": " + s.second + " bound " + std::to_string(i) + " is not " + intervals[i].alpha + " S + g on [" +
                            intervals[i].lo.str() + ", " + intervals[i].hi.str() + "]");
        }
        Q m = fr(get_or_null(cb.arr[i], "m"), name + " m");
        require(fr(get_or_null(rb.arr[i], "m"), name + " receipt m") == m, name + ": receipt bound " + std::to_string(i) + " differs from the certificate");
        result.ms.push_back(m);
    }
    return result;
}

}  // namespace d4s::legacy
